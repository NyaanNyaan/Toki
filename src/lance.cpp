#include "route.hpp"

namespace tsume::search {
namespace {
using Line = std::vector<Move>;
using View = std::span<const Move>;

int steps(int a, int b) {
    return std::abs(file(a)-file(b)) + std::abs(rank(a)-rank(b));
}

// Two checks by the same dropped lance meet different lance blocks.
// One half of the circuit has been observed. Try reconstructing the
// missing half by returning to the earlier arrangement around the king.
// The intervening horse check and moving block remain in place.
Line exchange(const Board& start, const Board& goal, int base, Budget& budget) {
    auto expand = [&](RouteStep current, auto push) {
        auto [b,turn,depth,last,previous] = current;
        MoveList legal;
        b.generate(turn,legal);
        if (turn==Defend && last.before==Knight && last.is_drop()) {
            // Of two flights allowing the same subsequent sacrifice,
            // prefer the one closer to the point of the lance drop.
            std::stable_sort(legal.begin(),legal.end(),[&](Move x, Move y) {
                return steps(x.to(),base)<steps(y.to(),base);
            });
        }
        const int column = file(base);
        for (Move m : legal) {
            if (turn==Attack) {
                if (previous.is_drop() && previous.before==Knight &&
                    (m.before!=Lance || !m.promotes())) continue;
                if (m.before==Lance) {
                    if (m.is_drop() ? m.to()!=base : file(m.to())!=column || !m.capture)
                        continue;
                } else if (m.before==Knight) {
                    if (m.is_drop()) {
                        if (!(b.pieces[Attack][Lance]&table::files[column]) ||
                            std::abs(file(m.to())-column)!=1) continue;
                    } else if (!m.promotes() || distance(m.from(),start.king[Defend])>2)
                        continue;
                } else continue;
                if (m.capture && m.capture!=Knight && m.capture!=Lance) continue;
            } else if (m.before==King) {
                if (std::abs(file(m.to())-column)>1 ||
                    ((last.promotes() || m.capture) && m.to()!=last.to()) ||
                    (last.before==Lance && !last.promotes())) continue;
            } else if (!m.is_drop() || last.before!=Lance || last.promotes() ||
                       m.before!=(last.is_drop() ? Lance : Knight) ||
                       distance(m.to(),b.king[Defend])!=1) continue;
            push(m);
        }
    };
    return route(start,goal,4096,36,budget,expand);
}

// Keep all proposed moves legal even when an earlier exchange has
// changed a hand, opened a file or vacated the usual departure square.
struct Walk {
    Board b;
    Budget* budget;
    Line path;

    bool play(Move request) {
        if (path.size()>=MaxPly-1) return false;
        budget->visit(0);
        Side turn = Side(path.size()&1);
        MoveList list;
        b.generate(turn,list);
        Move m = list.find(request.code);
        if (!m) return false;
        path.push_back(m);
        b.play(turn,m);
        return true;
    }
    bool append(View moves) {
        for (Move m : moves) if (!play(m)) return false;
        return true;
    }
    bool advance(int from, int to, int x, int y) {
        return play(Move(from,to,Horse,0)) && play(Move(x,y,b.at(x),0));
    }
};

// A capture can open a line for a second, distant sacrifice. Draw the
// king to the other end of its shuttle with a knight and a promoted
// lance, let the newly freed slider give check, then give up the knight.
// On the last pass, try moving a knight from behind the lance instead.
bool divert(Walk& walk, Move lance, Move block, int other_king, int hole, int horse) {
    int king = walk.b.king[Defend];
    MoveList list;
    walk.b.generate(Attack,list);
    std::stable_sort(list.begin(),list.end(),[&](Move a, Move b) {
        return steps(a.to(),horse)<steps(b.to(),horse);
    });
    for (Move n : list) {
        if (n.before!=Knight || n.is_drop()!=(hole!=None) || n.capture || n.promotes()) continue;
        if (!n.is_drop() && (file(n.from())!=file(lance.to()) ||
                             distance(n.from(),lance.to())!=1)) continue;
        Walk s = walk;
        if (!s.play(n)) continue;
        MoveList flights;
        s.b.generate(Defend,flights);
        std::stable_sort(flights.begin(),flights.end(),[&](Move a, Move b) {
            int x = steps(king,a.to()), y = steps(king,b.to());
            if (x!=y) return x<y;
            int u = steps(a.to(),n.to()), v = steps(b.to(),n.to());
            return n.is_drop() ? u<v : u>v;
        });
        for (Move d : flights) {
            if (d.before!=King || d.capture) continue;
            Walk t = s;
            if (!t.play(d) || !t.play(Move(lance.to(),other_king,Lance,Lance,true)) ||
                !t.play(Move(d.to(),other_king,King,ProLance))) continue;
            if (hole==None) {
                walk = std::move(t);
                return true;
            }
            if (!t.play(lance) || !t.play(block)) continue;
            MoveList attacks;
            t.b.generate(Attack,attacks);
            for (Move a : attacks) {
                if (a.is_drop() || !a.capture || a.before==Lance || !a.promotes() ||
                    !(bit(hole)&table::between[a.from()][a.to()])) continue;
                Walk u = t;
                if (!u.play(a)) continue;
                MoveList replies;
                u.b.generate(Defend,replies);
                for (Move f : replies) {
                    if (f.to()!=a.to() || !f.capture) continue;
                    Walk v = u;
                    if (!v.play(f) || !v.play(Move(n.to(),king,Knight,0,true)) ||
                        !v.play(Move(other_king,king,King,ProKnight))) continue;
                    walk = std::move(v);
                    return true;
                }
            }
        }
    }
    return false;
}

// On the next trip the horse can sometimes take one more step if a
// different check first draws a defender onto that square.
bool extra_step(Walk& walk, int last, int block, int shift) {
    int next = last+shift;
    if (unsigned(next)>=81) return false;
    MoveList checks;
    walk.b.generate(Attack,checks);
    for (Move a : checks) {
        if (a.from()==last || a.to()!=next || a.is_drop()) continue;
        Walk s = walk;
        if (!s.play(a)) continue;
        MoveList replies;
        s.b.generate(Defend,replies);
        for (Move d : replies) {
            if (d.to()!=next || !d.capture) continue;
            Walk t = s;
            if (!t.play(d) || !t.advance(last,next,block,block+shift)) continue;
            walk = std::move(t);
            return true;
        }
    }
    return false;
}

// Spend a spare pawn in the approach if an alternative king flight
// and a checking pawn sacrifice lead to the same destination. Try the
// latest such flight so that the original setup changes as little as
// possible. Replay also checks double pawns and all remaining drops.
void spend_pawn(Walk& w, View approach) {
    if (!number(w.b.hand[Attack],Pawn)) return;
    Board b = w.b;
    for (int i=int(approach.size())-1; i>=1; --i) {
        Move m = w.path[i];
        b.undo(Side(i&1),m);
        if (!(i&1) || m.before!=King || m.capture || !number(b.hand[Attack],Pawn) ||
            rank(m.to())==0) continue;
        int back = m.to()-9;
        Walk test{b,w.budget,Line(approach.begin(),approach.begin()+i)};
        if (test.play(Move(m.from(),back,King,0)) && !test.path.back().capture &&
            test.play(Move::drop(Pawn,m.to())) && test.play(Move(back,m.to(),King,Pawn)) &&
            test.append(approach.subspan(i+1)) && test.b.key==w.b.key) {
            w = std::move(test);
            return;
        }
    }
}

// Join the known and reconstructed half-circuits by moving the horse
// out along two neighbouring diagonals. The defender interposes the
// same piece in alternation. Only try a reversal after a capture.
Line project(const Board& root, View approach, View known, int& period, Budget& budget) {
    Walk w{root,&budget,{}};
    if (!w.append(approach)) return {};
    spend_pawn(w,approach);
    Board aim = w.b;
    if (!w.append(known)) return {};
    Move block = approach.back(), lance = approach[approach.size()-2];
    int shift = block.to()-known.back().to(), king = w.b.king[Defend];
    if (aim.king[Defend]!=king+shift) return {};

    MoveList list;
    w.b.generate(Attack,list);
    Move horse{}, interpose{};
    for (Move m : list) {
        if (m.is_drop() || m.after()!=Horse || m.capture || distance(m.to(),king)<3) continue;
        Board b = w.b;
        b.play(Attack,m);
        MoveList replies;
        b.generate(Defend,replies);
        for (Move d : replies) {
            if (!d.interposes() || d.promotes() || distance(d.from(),d.to())!=1) continue;
            horse = m;
            interpose = d;
            break;
        }
        if (horse) break;
    }
    if (!horse || !w.play(horse) || !w.play(interpose)) return {};

    // The distant pieces must be unchanged in the target. These two
    // edits specify the goal only. route() verifies the actual path.
    int stop = interpose.to();
    if (aim.cell[horse.from()]!=piece(Attack,horse.before) || aim.cell[horse.to()] ||
        aim.cell[interpose.from()]!=piece(Defend,interpose.before) || aim.cell[stop] ||
        unsigned(stop+shift)>=81) return {};
    aim.play(Attack,horse);
    aim.play(Defend,interpose);
    auto missing = exchange(w.b,aim,lance.to(),budget);
    if (missing.empty()) return {};
    std::vector<int> track{horse.to()};
    while (track.size()<=16) {
        bool outward = track.size()&1;
        if (!w.append(outward ? View(missing) : known)) return {};
        int k = w.b.king[Defend], from = track.back();
        int x = outward ? stop : stop+shift, y = outward ? stop+shift : stop;
        w.b.generate(Attack,list);
        for (Move m : list) {
            if (m.from()!=from || steps(from,m.to())!=1 || steps(from,k)>=steps(m.to(),k))
                continue;
            Walk t = w;
            if (!t.play(m) || !t.play(Move(x,y,interpose.before,0))) continue;
            w = std::move(t);
            track.push_back(m.to());
            break;
        }
        if (track.back()==from) return {};
        if (w.path[w.path.size()-2].capture) break;
    }
    if (track.size()<5 || !(track.size()&1) || !w.path[w.path.size()-2].capture) return {};
    auto inward = [&] {
        for (int j=int(track.size())-2; j>=1; --j) {
            int x = (j&1) ? stop : stop+shift, y = (j&1) ? stop+shift : stop;
            if (!w.append((j&1) ? View(missing) : known) ||
                !w.advance(track[j+1],track[j],x,y)) return false;
        }
        return w.append(known);
    };
    int last = track.back();
    if (!inward() || !divert(w,lance,block,king+shift,last,track[1])) return {};

    // After the diversion, the lance stands one block farther back.
    // Replay its first capture and knight interposition to bring the
    // two arrangements back in sync, then follow the same track.
    if (!w.advance(track[1],track[2],stop+shift,stop)) return {};
    bool matched = false;
    for (int i=0; i+1<int(known.size()); i+=2) {
        if (known[i].from()!=lance.to() || known[i].to()!=block.to() ||
            known[i+1].before!=Knight) continue;
        if (!w.append(known.subspan(i,2))) return {};
        matched = true;
        break;
    }
    if (!matched) return {};
    Line adjusted = missing;
    for (auto& m : adjusted) {
        if (m.from()!=lance.to() || m.before!=Lance) continue;
        m = Move(block.to(),m.to(),Lance,Knight,m.promotes());
        break;
    }
    for (int j=3; j<int(track.size()); ++j) {
        int x = (j&1) ? stop : stop+shift, y = (j&1) ? stop+shift : stop;
        if (!w.append(j==3 ? View(adjusted) : (j&1) ? View(missing) : known) ||
            !w.advance(track[j-1],track[j],x,y)) return {};
    }
    if (!w.append(missing) || !extra_step(w,last,stop,shift) || !w.append(known) ||
        !w.advance(last+shift,last,stop+shift,stop) || !inward() ||
        !divert(w,lance,block,king+shift,None,track[1])) return {};
    period = int(missing.size()+known.size()+4)/2;
    return std::move(w.path);
}
}  // namespace

Line lance_cycle(const Board& root, View path, int& period,
                 std::vector<Key>& tried, Budget& budget) {
    if (tried.size()>=32) return {};
    int previous = -1;
    for (int j=0; j+1<int(path.size()) && j<144; j+=2) {
        if (path[j].before!=Lance || !path[j].is_drop() ||
            path[j+1].before!=Lance || !path[j+1].is_drop()) continue;
        int i = std::exchange(previous,j);
        if (i<0 || j-i<8 || j-i>64 || path[i]!=path[j] ||
            std::abs(path[i+1].to()-path[j+1].to())!=9) continue;
        int knights = 0;
        for (int n=i+2; n<j; ++n)
            if (path[n].is_drop() && path[n].before==Knight) ++knights;
        if (knights<2) continue;
        Key key = 0;
        for (Move m : path.first(j+2)) key = key*0x9e3779b185ebca87ULL+m.code;
        if (std::find(tried.begin(),tried.end(),key)!=tried.end()) return {};
        tried.push_back(key);
        return project(root,path.first(i+2),path.subspan(i+2,j-i),period,budget);
    }
    return {};
}
}  // namespace tsume::search
