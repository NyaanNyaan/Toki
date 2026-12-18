#include "engine.hpp"
#include <deque>
#include <unordered_set>

namespace tsume::search {
namespace {

// A horse moves in a staircase while the king alternates between two
// squares. Locate an observed entry into the chase by a bishop drop.
struct Chase {
    int start, promote, end;
};
Chase detect(std::span<const Move> line) {
    int last = -1;
    int size = int(line.size());
    for (int i=0; i+1<size; i+=2) {
        if (line[i].is_drop() && line[i].before==Bishop) last = i;
        if (last<0 || line[i].before!=Bishop || !line[i].promotes() ||
            line[i].from()!=line[last].to() || line[i+1].before!=King) continue;
        int j = i+2;
        while (j+1<size && line[j].before==Horse && line[j].from()==line[j-2].to() &&
               distance(line[j].from(),line[j].to())==1 && line[j+1].before==King &&
               line[j+1].to()==line[j-1].from() && line[j+1].from()==line[j-1].to()) j+=2;
        if (j-i>=14) return {last,i,j};
    }
    return {};
}

using Line = std::vector<Move>;
struct Exhausted {};
struct Trial {
    Budget& budget;
    int left = 32'768;
};
struct Path {
    Board b;
    Line line;
    Trial& trial;
    Side side() const { return Side(line.size()&1); }
    void play(Move m) {
        if (line.size()>=1024) throw Exhausted{};
        b.play(side(),m);
        line.push_back(m);
    }
    void generate(MoveList& moves) const {
        if (!trial.left--) throw Exhausted{};
        trial.budget.visit(int(line.size()));
        b.generate(side(),moves);
    }
    bool add(Move hint) {
        MoveList list;
        generate(list);
        Move m = list.find(hint.code);
        if (!m) return false;
        play(m);
        return true;
    }
    void adopt(Path& next) {
        b = next.b;
        line = std::move(next.line);
    }
};

// A bishop can reach the same square after first inducing a pawn
// block. This replenishes the pawn spent at the end of each pass.
bool enter(Path& p, Move drop) {
    int square = drop.to(), king = p.b.king[Defend];
    int far = square+(square-king)/distance(square,king);
    if (far>=0 && far<81 && distance(square,far)==1) {
        Path trial = p;
        if (trial.add(Move::drop(Bishop,far)) &&
            trial.add(Move::drop(Pawn,square)) &&
            trial.add(Move(far,square,Bishop,Pawn))) {
            p.adopt(trial);
            return true;
        }
    }
    return p.add(drop);
}

// A legal seven-ply circuit can lead to exactly the same position as
// a king flight. Including the block in the hint lets the second pass
// examine the interposition and its alternatives before the direct flight.
bool circuit(Path& p, Move flight) {
    Board next = p.b;
    next.play(Defend,flight);
    MoveList drops, takes, checks;
    p.generate(drops);
    for (Move d : drops) {
        if (!d.is_drop() || d.before!=Pawn) continue;
        Path first = p;
        first.play(d);
        first.generate(takes);
        for (Move t : takes) {
            if (t.to()!=d.to() || t.promotes()) continue;
            Path a = first;
            a.play(t);
            if (!a.add(flight)) continue;
            a.generate(checks);
            for (Move c : checks) {
                if (!c.is_drop() || c.before!=Pawn) continue;
                Path q = a;
                q.play(c);
                if (q.add(Move(flight.to(),c.to(),King,Pawn)) &&
                    q.add(Move(t.to(),t.from(),t.before,0)) &&
                    q.add(Move(c.to(),flight.to(),King,0)) && same_position(q.b,next)) {
                    p.adopt(q);
                    return true;
                }
            }
        }
    }
    return false;
}

Line add_circuits(const Board& b, const Line& line, Trial& trial, int range = 2,
                  bool keep_blocks = false) {
    Path plan{b,{},trial};
    for (std::size_t i=0; i<line.size(); ++i) {
        Move m = line[i];
        // Leave a flight alone if the very next check already induces
        // a knight block. The short exchange has priority in that case.
        bool block = keep_blocks && i+2<line.size() && line[i+2].is_drop() &&
                     line[i+2].before==Knight;
        if (!block && plan.side()==Defend && m.before==King && !m.capture &&
            plan.line.back().after()==Horse && distance(m.from(),plan.line.back().to())>=range &&
            circuit(plan,m)) continue;
        plan.play(m);
    }
    return std::move(plan.line);
}

// The knight promotes, then gives itself up after a variable number of
// horse checks. The extra flight lets the horse change diagonals, take a
// new knight and return to the start. Search only for a legal suggestion.
struct KnightExchange {
    int base;
    Move drop, flight, promote, back, offer, take;

    bool start(Path& p) const {
        return p.add(drop) && p.add(flight) && p.add(promote) && p.add(back);
    }

    bool lap(Path& p) const {
        Path first = p;
        if (!start(first)) return false;
        struct State { Path path; int horse; bool traded; };
        std::deque<State> queue;
        std::unordered_set<Key> seen;
        auto push = [&](Path& q, int horse, bool traded) {
            // A collision can only discard a proposed route. Bound the
            // space used for copies of the line even on an open board.
            if (seen.size()<512 && seen.insert(q.b.key).second)
                queue.push_back({std::move(q),horse,traded});
        };
        push(first,base,false);
        MoveList checks;
        while (!queue.empty()) {
            State cur = std::move(queue.front());
            queue.pop_front();
            auto& x = cur.path;
            int king = x.b.king[Defend];
            if (cur.traded && king==flight.from() && cur.horse==base &&
                number(x.b.hand[Attack],Knight)==number(p.b.hand[Attack],Knight)) {
                p.adopt(x);
                return true;
            }
            if (!cur.traded && king==flight.from()) {
                Path q = x;
                if (q.add(offer) && q.add(take)) push(q,cur.horse,true);
            }
            // On the way back prefer taking material to an equally
            // short walk on an empty diagonal.
            int to = king==flight.from() ? flight.to() : flight.from();
            x.generate(checks);
            for (bool capture : {true,false}) for (Move m : checks) {
                if (m.from()!=cur.horse || m.before!=Horse || distance(m.from(),m.to())!=1 ||
                    bool(m.capture)!=capture || (king==take.to() && !capture)) continue;
                Path q = x;
                q.play(m);
                if (!q.b.at(to) && q.add(Move(king,to,King,0))) push(q,m.to(),cur.traded);
            }
        }
        return false;
    }

    // When the last knight cannot be replaced, try a drop against
    // the other king square. The suffix search examines every reply.
    void finish(Path& p) const {
        MoveList moves, drops;
        p.generate(moves);
        int king = flight.from();
        for (Move m : moves) {
            if (m.from()!=base || distance(m.to(),base)!=1 ||
                distance(m.to(),king)>=distance(base,king)) continue;
            Path q = p;
            q.play(m);
            if (!q.add(flight)) continue;
            q.generate(drops);
            for (Move d : drops) if (d.before==Knight && d.is_drop()) {
                q.play(d);
                p.adopt(q);
                return;
            }
        }
    }
};

// The same knight can be taken by the king, letting the horse
// change diagonals, or by another defender, vacating a square.
// Look for a check inducing a knight interposition on this square.
// The checking piece gives itself up, the defender returns and the
// knight becomes available to the attacker again.
struct DoubleExchange {
    KnightExchange e;

    bool block(Path& p, Move defend) const {
        int at = defend.from();
        MoveList checks, takes;
        p.generate(checks);
        for (Move m : checks) {
            if (m.is_drop() || m.before==Horse) continue;
            // Keep a rook or dragon available for the finish.
            if (raw(m.before)==Rook && !many(p.b.pieces[Attack][Rook])) continue;
            Path q = p;
            q.play(m);
            if (!q.add(Move::drop(Knight,at))) continue;
            q.generate(takes);
            for (bool promote : {true,false}) for (Move a : takes) {
                if (a.from()!=m.to() || a.to()!=at || a.promotes()!=promote) continue;
                Path r = q;
                r.play(a);
                if (r.add(Move(defend.to(),at,defend.after(),a.after()))) {
                    p.adopt(r);
                    return true;
                }
            }
        }
        return false;
    }

    // Try to substitute a different recapture at the tip of the
    // staircase. Walk backwards along the original diagonal.
    bool pass(Path& p, std::span<const Move> lap, Move defend) const {
        std::size_t k = 4;
        while (k+1<lap.size() && lap[k]!=e.offer) k+=2;
        if (k<6 || k+1>=lap.size()) return false;
        Path q = p;
        for (auto m : lap.first(k+1)) if (!q.add(m)) return false;
        if (!q.add(defend)) return false;
        for (std::size_t i=k; i>4; i-=2) {
            Move h = lap[i-2];
            if (h.before!=Horse || !q.add(Move(h.to(),h.from(),Horse,0)) ||
                !q.add(q.b.king[Defend]==e.flight.from() ? e.flight : e.back)) return false;
            if (i==k && !block(q,defend)) return false;
        }
        if (q.b.king[Defend]!=e.flight.from() ||
            number(q.b.hand[Attack],Knight)!=number(p.b.hand[Attack],Knight)) return false;
        p.adopt(q);
        return true;
    }

    Line plan(const Board& b, std::span<const Move> prefix, Move defend,
              int& period, Trial& trial) const {
        Path p{b,{},trial};
        for (Move m : prefix) if (!p.add(m)) return {};
        if (!e.lap(p)) return {};
        period = int(p.line.size()-prefix.size())/2;
        // Locate the next knight. The route towards it can be reused
        // for several exchanges before taking it with the horse.
        Path end = p;
        if (!e.lap(end)) return {};
        auto lap = std::span(end.line).subspan(p.line.size());
        int count = 0;
        while (count<8 && pass(p,lap,defend)) ++count;
        if (!count || !e.lap(p) || !e.start(p)) return {};
        return add_circuits(b,p.line,trial,2,true);
    }
};

// Find a knight check, promotion and sacrifice with intervening
// horse checks. The capturing defender may vary between laps.
int knight_offer(std::span<const Move> a, int i) {
    if (a[i-2].after()!=Horse || !a[i].is_drop() || a[i].before!=Knight ||
        a[i+1].before!=King || a[i+2].from()!=a[i].to() || !a[i+2].promotes() ||
        a[i+3].before!=King || a[i+3].to()!=a[i+1].from()) return 0;
    int j = i+4, n = int(a.size());
    while (j+1<n && a[j].before==Horse && a[j+1].before==King) j+=2;
    if (j+1>=n || j==i+4 || a[j].from()!=a[i+2].to() ||
        a[j+1].to()!=a[j].to()) return 0;
    return j;
}

Line knight_chase(const Board& b, std::span<const Move> a, Trial& trial) {
    int n = int(a.size());
    for (int i=2; i+9<n; i+=2) {
        int j = knight_offer(a,i);
        if (!j || a[j+1].before!=King) continue;
        KnightExchange exchange{a[i-2].to(),a[i],a[i+1],a[i+2],a[i+3],a[j],a[j+1]};
        Path p{b,{},trial};
        for (Move m : a.first(i)) {
            // Keep the silver's backward diagonals for the pawn circuit.
            if (p.side()==Attack && m.before==Silver && m.promotes() &&
                p.add(Move(m.from(),m.to(),Silver,m.capture))) continue;
            if (!p.add(m)) return {};
        }
        int laps = 0;
        while (laps<16 && exchange.lap(p)) ++laps;
        if (laps<2) return {};
        exchange.finish(p);
        // A close check leaves only one interposition square. Save
        // the longer replay for positions with competing blocks.
        return add_circuits(b,p.line,trial,3);
    }
    return {};
}

// Two horses can share a section of their tracks. One must be clear
// of the intersection before the other can go through. Find a second
// staircase by trying a different pair of king squares.
using Track = std::vector<int>;
struct Crossing {
    int pivot, peer;
    Track primary, secondary;
    int third = None;

    static bool parallel(int a, int b) { return file(a)==file(b) || rank(a)==rank(b); }

    void extend(const Path& p, Track& points, int swing = None) {
        int king = p.b.king[Defend];
        MoveList checks, replies;
        p.generate(checks);
        for (Move m : checks) {
            if (m.from()!=points.back() || m.capture || distance(m.from(),m.to())!=1 ||
                !parallel(m.from(),m.to()) ||
                std::find(points.begin(),points.end(),m.to())!=points.end()) continue;
            Path q = p;
            q.play(m);
            q.generate(replies);
            for (Move r : replies) {
                if (r.before!=King || r.capture || !parallel(r.from(),r.to()) || r.to()==peer)
                    continue;
                if (swing!=None && r.to()!=(king==pivot ? swing : pivot)) continue;
                Path t = q;
                t.play(r);
                points.push_back(m.to());
                if (r.to()==pivot && points.size()>secondary.size()) {
                    secondary = points;
                    third = r.from();
                }
                extend(t,points,swing==None ? r.to() : swing);
                points.pop_back();
            }
        }
    }

    bool walk(Path& p, const Track& track, int from, int to, int swing) const {
        while (from!=to) {
            int next = from+(from<to ? 1 : -1);
            int k = p.b.king[Defend];
            if (!p.add(Move(track[from],track[next],Horse,0)) ||
                !p.add(Move(k,k==pivot ? swing : pivot,King,0))) return false;
            from = next;
        }
        return true;
    }

    // Trade one flight for a detour with a pawn drop. The king
    // returns to the same square and the first horse walks back.
    bool place_pawn(Path& p, int& pawn) const {
        MoveList replies, checks;
        for (int j=int(primary.size())-1; j>0; j-=2) {
            Path x = p;
            if (!walk(x,primary,0,j-1,peer) ||
                !x.add(Move(primary[j-1],primary[j],Horse,0))) continue;
            x.generate(replies);
            for (Move d : replies) {
                if (d.before!=King || d.capture || d.to()==peer) continue;
                Path y = x;
                y.play(d);
                y.generate(checks);
                for (Move a : checks) {
                    if (!a.is_drop() || a.before!=Pawn) continue;
                    Path z = y;
                    z.play(a);
                    if (!z.add(Move(d.to(),peer,King,0)) || !walk(z,primary,j,0,peer)) continue;
                    p.adopt(z);
                    pawn = a.to();
                    return true;
                }
            }
        }
        return false;
    }

    // Once the second horse has crossed back, the pawn can draw the
    // king onto a new diagonal. Collect a pawn with the first horse.
    bool collect_pawn(Path& p, int pawn) const {
        MoveList checks, takes;
        for (int j=1; j<int(primary.size()); j+=2) {
            Path x = p;
            if (!walk(x,primary,0,j,peer)) break;
            x.generate(checks);
            for (Move a : checks) {
                if (a.from()!=pawn) continue;
                Path y = x;
                y.play(a);
                if (!y.add(Move(peer,a.to(),King,a.after()))) continue;
                y.generate(takes);
                for (Move t : takes) {
                    if (t.from()!=primary[j] || t.capture!=Pawn || distance(t.from(),t.to())!=1)
                        continue;
                    Path z = y;
                    z.play(t);
                    if (!z.add(Move(a.to(),pivot,King,0)) ||
                        !z.add(Move(t.to(),t.from(),Horse,0)) ||
                        !z.add(Move(pivot,peer,King,0)) || !walk(z,primary,j,0,peer)) continue;
                    p.adopt(z);
                    return true;
                }
            }
        }
        return false;
    }

    Line run(Path& p) {
        Bits rest = p.b.pieces[Attack][Bishop] & p.b.pieces[Attack][King] & ~bit(primary[0]);
        if (!rest) return {};
        Track points{first(rest)};
        extend(p,points);
        if (secondary.size()<5) return {};
        int len = int(secondary.size())-1, laps = 0;
        for (; laps<9; ++laps) {
            Path q = p;
            int pawn;
            if (!walk(q,secondary,0,len,third) || !place_pawn(q,pawn) ||
                !walk(q,secondary,len,0,third)) break;
            if (!collect_pawn(q,pawn)) {
                q.add(Move(primary[0],primary[1],Horse,0));
                p.adopt(q);
                break;
            }
            p.adopt(q);
        }
        if (laps<2) return {};
        return std::move(p.line);
    }
};

Line crossing(const Board& b, std::span<const Move> a, Trial& trial) {
    if (!many(b.pieces[Attack][Bishop] & b.pieces[Attack][King])) return {};
    // Read the first staircase backwards starting at its inner end.
    for (int i=(int(a.size())&~1)-2; i>=16; i-=2) {
        if (a[i].before!=Horse || a[i+1].before!=King) continue;
        Crossing c{a[i+1].to(),a[i+1].from(),{a[i].to()},{}};
        for (int j=i; j>=0; j-=2) {
            Move m = a[j], d = a[j+1];
            if (m.before!=Horse || m.capture || d.capture || d.before!=King ||
                m.to()!=c.primary.back() || distance(m.from(),m.to())!=1 ||
                !Crossing::parallel(m.from(),m.to()) || (j<i && d.to()!=a[j+3].from())) break;
            c.primary.push_back(m.from());
        }
        if (c.primary.size()<8 || c.primary.size()%2==1) continue;
        Path p{b,{},trial};
        for (Move m : a.first(i+2)) if (!p.add(m)) return {};
        return c.run(p);
    }
    return {};
}


// Look for a bishop block against a lance drop beside the king.
// The king returns to the entry square and the bishop is back in hand.
bool recover_bishop(Path& p, int king) {
    MoveList checks;
    p.generate(checks);
    for (Move a : checks) {
        if (!a.is_drop() || a.before!=Lance || distance(a.to(),king)!=1) continue;
        Path q = p;
        q.play(a);
        if (!q.add(Move::drop(Bishop,king))) continue;
        if (!q.add(Move(a.to(),king,Lance,Bishop,true)) &&
            !q.add(Move(a.to(),king,Lance,Bishop))) continue;
        if (q.add(Move(q.b.king[Defend],king,King,Lance))) {
            p.adopt(q);
            return true;
        }
    }
    return false;
}

// Collect a distant piece, then let a pawn take the horse. A lance
// may be interposed and captured first. If the cycle finally breaks,
// try solving from the last horse check, including every legal reply.
bool collect(Path& p, int horse, int king, Line& finish) {
    MoveList checks, replies, others;
    p.generate(checks);
    for (Move a : checks) {
        if (a.from()!=horse || !a.capture || distance(a.to(),p.b.king[Defend])<3) continue;
        Path first = p;
        first.play(a);
        first.generate(replies);
        auto taken = [&](const Path& before, Move m) {
            if (m.before==King || m.capture!=Horse) return false;
            if (finish.empty()) finish = before.line;
            if (m.before!=Pawn) return false;
            Path q = before;
            q.play(m);
            if (!recover_bishop(q,king)) return false;
            p.adopt(q);
            return true;
        };
        for (Move r : replies) if (taken(first,r)) return true;
        for (int k=1; k<=8; ++k) for (Move r : replies) {
            if (!r.is_drop() || distance(r.to(),a.to())!=k) continue;
            Path q = first;
            q.play(r);
            if (!q.add(Move(a.to(),r.to(),Horse,r.before))) continue;
            q.generate(others);
            for (Move d : others) if (taken(q,d)) return true;
        }
    }
    return false;
}

// Replace the pawn sacrificed on entry and clear the square occupied
// by the other pawn. Only then can the next chase follow the same path.
bool leave(Path& p, int king, int restore, int clear, Line& finish) {
    int horse = p.line[p.line.size()-2].to();
    Path first = p;
    if (!first.add(Move::drop(Pawn,restore))) return false;
    MoveList replies, checks;
    first.generate(replies);
    for (Move d : replies) {
        if (d.before!=King || d.capture) continue;
        Path after = first;
        after.play(d);
        after.generate(checks);
        for (Move a : checks) {
            if (a.from()!=clear || a.before!=Pawn) continue;
            Path q = after;
            q.play(a);
            if (!q.add(Move(d.to(),a.to(),King,a.after())) ||
                distance(q.b.king[Defend],king)!=1) continue;
            if (collect(q,horse,king,finish)) {
                p.adopt(q);
                return true;
            }
        }
    }
    return false;
}

Line predict(const Board& b, std::span<const Move> observed, Chase chase, Trial& trial) {
    auto [start,promote,end] = chase;
    int restore = -1, clear = -1;
    for (int i=start; i<promote; i+=2) {
        Move m = observed[i];
        if (m.before!=Pawn) continue;
        if (m.is_drop()) clear = m.to();
        else if (observed[i+1].capture) restore = m.from();
    }
    if (restore<0 || clear<0) return {};
    Path path{b,{},trial};
    for (Move m : observed.first(start)) if (!path.add(m)) return {};
    int king = path.b.king[Defend];
    Line tail;
    int laps = 0;
    for (; laps<16; ++laps) {
        Path q = path;
        if (!enter(q,observed[start])) break;
        std::vector<Path> steps;
        for (int i=start+1; i<end; ++i) {
            if (!q.add(observed[i])) break;
            if (i>=promote && i%2) steps.push_back(q);
        }
        // The end of the staircase can move closer on successive laps.
        Line finish;
        auto it = steps.rbegin();
        while (it!=steps.rend() && !leave(*it,king,restore,clear,finish)) ++it;
        if (!finish.empty()) tail = std::move(finish);
        if (it==steps.rend()) break;
        path.adopt(*it);
    }
    if (laps<2 || tail.empty()) return {};
    return add_circuits(b,tail,trial);
}

// The rook trades on the two sides of a horse check may not occur
// in the most frequent king cycle. Keep a complete pair separately.
struct Trades {
    int first, across, second, end;
};
Trades find_trades(std::span<const Move> a) {
    int n = int(a.size());
    auto trade = [&](int i) {
        if (i+7>=n || a[i].before!=Dragon || a[i].capture!=Rook ||
            a[i+1].before!=King || a[i+1].capture!=Dragon ||
            !a[i+2].is_drop() || a[i+2].before!=Rook) return 0;
        for (int j=i+7; j<n && j<=i+15; j+=2)
            if (a[j]==Move::drop(Rook,a[i].to()) && a[j-1].after()==Dragon) return j+1;
        return 0;
    };
    for (int i=12; i+19<n; i+=2) {
        int across = trade(i);
        if (!across || across+3>=n || a[across].before!=Horse || a[across+1].before!=King ||
            a[i-2].before!=Horse || a[i-2].to()!=a[across].from()) continue;
        int second = across+2, end = trade(second);
        if (!end || end+1>=n || a[second].to()!=a[i].to() || a[end-2].to()!=a[i].from() ||
            a[end].from()!=a[across].to() || a[end].to()!=a[across].from() ||
            a[end+1]!=a[i-1]) continue;
        // Include the detour that consumes the pawn collected each lap.
        bool pawn = false;
        for (int j=second+4; j<end; j+=2)
            if (a[j].is_drop() && a[j].before==Pawn && a[j+1].capture==Pawn) pawn = true;
        if (!pawn) continue;
        int k = i;
        while (k>=2 && a[k-2].before==Horse && !a[k-2].capture &&
               distance(a[k-2].from(),a[k-2].to())==1 && a[k-1].before==King) k-=2;
        if (i-k>=8) return {i,across,second,end};
    }
    return {};
}

// Move to a parallel staircase by capturing a pawn or tokin, then
// walk back towards the observed inner endpoint of the second track.
bool bring_back(Path& p, int from, int to, Move flight, bool first) {
    int k = p.b.king[Defend];
    if (!first && from==to && k==flight.to()) return true;
    auto steps = [&](int s) { return std::abs(file(s)-file(to))+std::abs(rank(s)-rank(to)); };
    MoveList checks;
    p.generate(checks);
    for (Move m : checks) {
        if (m.from()!=from || m.before!=Horse || distance(m.from(),m.to())!=1 ||
            (first ? raw(m.capture)!=Pawn : steps(m.to())>=steps(from))) continue;
        Path q = p;
        q.play(m);
        int dest = k==flight.from() ? flight.to() : flight.from();
        if (!q.add(Move(k,dest,King,0)) || !bring_back(q,m.to(),to,flight,false)) continue;
        p.adopt(q);
        return true;
    }
    return false;
}

// Clearing a diagonal can enable another defender to take the dragon.
// Try a flank check with the rook just taken if the rook is safe there.
void final_rook(Path& p, Move offer) {
    if (!p.add(offer)) return;
    MoveList replies, checks;
    p.generate(replies);
    for (Move m : replies) {
        if (m.to()!=offer.to() || m.before==King) continue;
        Path q = p;
        q.play(m);
        int king = q.b.king[Defend];
        q.generate(checks);
        for (Move a : checks) {
            if (!a.is_drop() || a.before!=Rook || rank(a.to())!=rank(king) ||
                distance(a.to(),king)<2 || q.b.attackers(a.to(),Defend)) continue;
            q.play(a);
            p.adopt(q);
            return;
        }
    }
}

Line rotate_rooks(const Board& b, std::span<const Move> a, Trial& trial) {
    auto [start,across,second,end] = find_trades(a);
    if (!end) return {};
    Path p{b,{},trial};
    auto add = [&](Path& q, int i, int j) {
        for (; i<j; ++i) if (!q.add(a[i])) return false;
        return true;
    };
    if (!add(p,0,end)) return {};
    int laps = 0;
    for (int length=2; length<=18; length+=2) {
        Path q = p;
        if (!add(q,end,end+2)) break;
        // The horse reached the inner endpoint on the first pass.
        // Reverse a longer part of that path on each subsequent lap.
        int t = 0;
        while (t<std::min(length,start/2)) {
            Move m = a[start-2*t-2], k = a[start-2*t-1];
            if (m.before!=Horse || m.capture || k.before!=King || k.capture) break;
            if (!q.add(Move(m.to(),m.from(),Horse,0)) ||
                !q.add(Move(k.to(),k.from(),King,0))) return {};
            ++t;
        }
        int from = q.line[q.line.size()-2].to();
        Path next = q;
        if (t<length || !add(next,start,across) ||
            !bring_back(next,from,a[across].to(),a[across+1],true) || !add(next,second,end)) {
            final_rook(q,a[start]);
            p.adopt(q);
            break;
        }
        p.adopt(next);
        ++laps;
    }
    if (laps<2) return {};
    return std::move(p.line);
}

// Exchanging the two sliders can restore an earlier pawn on the same
// rank. Predict the successive returns of the king and both sliders.
// Each step clears the first pawn or shifts one to the previous hole.
struct PawnRow {
    int home, block; // king after taking the rook, then after taking the horse
    Bits row;

    // Interpose the rook at different points of a single observed
    // horse chase. On the final lap let the horse take the last pawn.
    bool take_rook(Path& p, std::span<const Move> chase, Bits remaining) const {
        Path walk = p;
        for (int i=0; i<int(chase.size()); ++i) {
            Move m = chase[i];
            if (i&1) {
                if (m.before!=King) break;
            } else if (i && (raw(m.before)!=Bishop || m.from()!=chase[i-2].to())) break;
            if (!walk.add(m)) break;
            if (i&1 || m.after()!=Horse || (walk.b.pieces[Defend][Pawn]&row)!=remaining)
                continue;
            Path q = walk;
            int king = q.b.king[Defend];
            if (q.add(Move::drop(Rook,block)) && q.add(Move(m.to(),block,Horse,Rook)) &&
                q.add(Move(king,block,King,Horse))) {
                p.adopt(q);
                return true;
            }
        }
        return false;
    }

    // Search for a short return: the rook takes a pawn and a bishop,
    // then either the king or an interposed pawn takes the rook. Keep
    // the king on its file. Allow a pawn drop by each side.
    bool restore(Path& p, int target, int dest, int rook, int depth, bool gave, bool received) const {
        if (depth>=12) return false;
        MoveList list;
        p.generate(list);
        Side side = p.side();
        bool took = p.b.cell[target]!=piece(Defend,Pawn);
        for (Move m : list) {
            if (m.promotes()) continue;
            bool end = false;
            if (side==Attack) {
                if (m.is_drop()) {
                    if (m.before!=Pawn || gave) continue;
                } else if (m.from()!=rook) continue;
                else if (m.capture==Bishop) {
                    if (!took || m.to()!=dest) continue;
                } else if (m.capture) {
                    if (m.capture!=Pawn || m.to()!=target) continue;
                } else if (!took || (m.to()!=block && m.to()!=target+block-home)) continue;
            } else if (m.is_drop()) {
                if (m.before==Pawn) {
                    if (dest==home || received ||
                        !(table::step[piece(Defend,Pawn)][m.to()] & bit(dest))) continue;
                } else if (m.before!=Bishop || m.to()!=dest || !took) continue;
            } else if (m.capture==Rook) {
                if (m.to()!=dest || m.before!=(dest==home ? King : Pawn) ||
                    !number(p.b.hand[Attack],Bishop) || !took) continue;
                end = true;
            } else if (m.before!=King || file(m.to())!=file(home) || distance(m.to(),home)>1 ||
                       (m.capture && m.capture!=Pawn)) continue;

            p.play(m);
            if (end) {
                if (p.b.king[Defend]==home && (dest==home || received)) return true;
            } else if (restore(p,target,dest,side==Attack && !m.is_drop() ? m.to() : rook,depth+1,
                               gave || (side==Attack && m.is_drop()),
                               received || (side==Defend && m.is_drop() && m.before==Pawn))) {
                return true;
            }
            p.line.pop_back();
            p.b.undo(side,m);
        }
        return false;
    }

    Line predict(const Board& b, const Line& observed, int start, int& period, Trial& trial) const {
        Path p{b,{},trial};
        for (int i=0; i<start; ++i) p.play(observed[i]);
        auto chase = std::span(observed).subspan(start);
        Hand hand = p.b.hand[Attack];
        if (p.b.king[Defend]!=home || !number(hand,Bishop) || !number(p.b.hand[Defend],Rook))
            return {};
        Bits left = p.b.pieces[Defend][Pawn]&row;
        int cells[9], size = 0;
        for (Bits a=left; a;) cells[size++] = pop(a);
        if (size<3 || (cells[0]<home && cells[size-1]>home)) return {};
        if (cells[0]<home) std::reverse(cells,cells+size);
        // The sum of one-based indices of the remaining pawns strictly
        // decreases. A restored pawn becomes the next target.
        while (left) {
            int j = 0;
            while (!(left & bit(cells[j]))) ++j;
            bool last = !j && !many(left);
            if (!take_rook(p,chase,last ? 0 : left)) return {};
            if (last) {
                p.add(Move::drop(Pawn,home));
                return std::move(p.line);
            }
            int target = cells[j], dest = j ? cells[j-1] : home;
            int rook = target+block-home;
            if (!p.add(Move::drop(Rook,rook)) || !restore(p,target,dest,rook,1,false,false))
                return {};
            if (!period) period = (int(p.line.size())-start)/2;
            left ^= bit(target);
            if (j) left |= bit(dest);
            if ((p.b.pieces[Defend][Pawn]&row)!=left || p.b.hand[Attack]!=hand) return {};
        }
        return {};
    }
};

std::vector<HorseRoute::Ending> extend_route(const HorseRoute& r, const Board& root, Trial& trial) {
    Path p{root,{},trial};
    for (Move m : r.entry) p.play(m);
    auto play = [&](const Line& line) {
        for (Move m : line) if (!p.add(m)) return false;
        return true;
    };
    int at = 0;
    auto square_at = [&](int i) { return r.start+i*r.stride; };
    auto turn = [&](int end) {
        while (at!=end) {
            int next = at+(at<end ? 1 : -1);
            int via = square_at(std::min(at,next))+r.step;
            if (!p.add(Move(square_at(at),via,Horse,0)) || !play(r.first_leg) ||
                !p.add(Move(via,square_at(next),Horse,0)) ||
                !play(next==end ? r.approach : r.second_leg)) return false;
            at = next;
        }
        int from = square_at(at);
        return p.add(Move(from,from+r.shift,Horse,0));
    };
    auto resume = [&] {
        int to = square_at(at);
        return play(r.outward) && p.add(Move(to+r.shift,to,Horse,0)) && play(r.inward);
    };
    if (!turn(r.far) || !resume()) return {};
    // Alternate between the clear end and the next remaining target.
    // The distance covered on the return trip grows on every pass.
    int captures = 0;
    for (int i=r.far-1; i>=0; --i) {
        int target = square_at(i)+r.shift;
        if (target<0 || target>=81 || distance(square_at(i),target)!=1) return {};
        if (!(p.b.side[Defend]&bit(target))) continue;
        if (!turn(i) || !resume() || !turn(r.far) || !resume()) return {};
        ++captures;
    }
    if (captures<3) return {};

    // Once all targets are gone, try switching to a slider check
    // instead of sending the horse back. Test each ending separately.
    std::vector<HorseRoute::Ending> result;
    const Board pos = p.b;
    const auto length = p.line.size();
    for (int i=r.far-1; i>=0 && result.size()<8; --i) {
        p.line.resize(length);
        p.b = pos;
        at = r.far;
        if (!turn(i) || !p.add(r.outward.front())) continue;
        MoveList list;
        p.generate(list);
        for (Move m : list) {
            if (!m.is_drop() || (m.before!=Lance && m.before!=Rook && m.before!=Bishop)) continue;
            auto& end = result.emplace_back(p.b,p.line);
            end.board.play(Attack,m);
            end.line.push_back(m);
            if (result.size()==8) break;
        }
    }
    return result;
}

}  // namespace

void HorseRoute::observe(std::span<const Move> m) {
    if (far || m.size()<20) return;
    // At most eight diagonal steps and one pair of turning moves.
    int moves[18], n = 0;
    for (int i=0; i+1<int(m.size()) && n<18; i+=2) {
        Move h = m[i];
        if (h.before!=Horse || distance(h.from(),h.to())!=1) continue;
        if (n && h.from()!=m[moves[n-1]].to()) n = 0;
        moves[n++] = i;
    }
    if (n<2) return;
    int x = moves[0], y = moves[1];
    if (entry.empty()) {
        // First keep a short sample with the original move that
        // cleared the diagonal. A later sample may take a detour.
        if (y-x<8 || m[y].to()==m[x].from() || m[x+1].before==King ||
            m[x+1].from()!=m[y+1].to() || m[x+1].to()!=m[y+1].from()) return;
        int g = x-2;
        while (g>=0 && m[g+1]!=m[y+1]) g-=2;
        if (g<0 || x-g<6 || m[g].from()!=m[y].to() || m[g].is_drop()) return;
        bool exchange = false;
        for (int j=g+2; j+1<x; j+=2)
            if (m[j].is_drop() && m[j+1].is_drop()) exchange = true;
        if (!exchange) return;
        entry.assign(m.begin(),m.begin()+x);
        first_leg.assign(m.begin()+x+1,m.begin()+y);
        second_leg.assign(m.begin()+g+1,m.begin()+x);
        start = m[x].from();
        step = m[x].to()-start;
        stride = m[y].to()-start;
    }
    if (n<8 || m[x].from()!=start) return;
    for (int i=0; i+1<n; i+=2) {
        int c = moves[i], d = moves[i+1];
        if (m[c].from()!=start+i/2*stride) break;
        if (m[d].to()==m[c].from()) {
            // Two defenders swap blocking duties. The second one
            // leaves its last capture square for the first one's file.
            if (i<6 || m[c].capture || c-moves[i-1]<6 || d-c<6 ||
                m[c+1].from()!=first_leg.front().from() ||
                m[d+1].from()!=m[c-3].to() || m[d+1].to()!=second_leg.front().to()) break;
            approach.assign(m.begin()+moves[i-1]+1,m.begin()+c);
            outward.assign(m.begin()+c+1,m.begin()+d);
            inward = second_leg;
            inward.front() = m[d+1];
            shift = m[c].to()-m[c].from();
            far = i/2;
            break;
        }
        if (m[c].to()!=m[c].from()+step || m[d].to()!=m[c].from()+stride) break;
    }
}

std::vector<HorseRoute::Ending> HorseRoute::extend(const Board& root, Budget& budget) const {
    if (!far) return {};
    Trial trial{budget};
    try {
        return extend_route(*this,root,trial);
    } catch (Exhausted) { return {}; }
}

Line pawn_row(const Board& b, std::span<const Line> samples, int& span, Budget& budget) {
    Trial trial{budget};
    try {
        for (const auto& m : samples) {
            for (int i=1; i+8<int(m.size()); i+=2) {
                int x = m[i-1].to(), y = m[i].to();
                if (m[i-1].after()!=Rook || !m[i].is_drop() || m[i].before!=Bishop ||
                    m[i+1].to()!=y || m[i+1].from()!=x || m[i+2].before!=King ||
                    m[i+2].to()!=y || m[i+3].before!=Bishop || !m[i+3].is_drop() ||
                    file(x)!=file(y) || distance(x,y)!=1) continue;
                PawnRow scan{y,x,Bits(511)<<(9*rank(y))};
                int period = 0;
                auto line = scan.predict(b,m,i+3,period,trial);
                if (!line.empty()) {
                    span = period;
                    return line;
                }
            }
        }
    } catch (Exhausted) {}
    return {};
}

void sample_rooks(std::span<const Move> path, std::vector<Move>& example) {
    int end = find_trades(path).end;
    if (end) example.assign(path.begin(),path.begin()+end+2);
}

Line knight_blocks(const Board& root, std::span<const Move> observed,
                   int& period, Budget& budget) {
    int length = int(observed.size());
    for (int i=2; i+11<length; i+=2) {
        int j = knight_offer(observed,i);
        if (!j) continue;
        Move other{};
        for (int k=j; k+3<length; k+=2) {
            if (observed[k]!=observed[j] || observed[k+1].to()!=observed[k].to() ||
                observed[k+1].before==King || !observed[k+1].capture) continue;
            Move block = Move::drop(Knight,observed[k+1].from());
            for (int d=k+3; d<length && d<k+32; d+=2) {
                if (observed[d]==block) other = observed[k+1];
            }
            if (other) break;
        }
        if (!other) continue;
        // One bounded attempt per initial diagram, even when no legal
        // continuation with the desired exchanges can be built.
        period = (j-i+2)/2;
        Trial trial{budget};
        try {
            Move take(observed[i+1].from(),observed[j].to(),King,observed[j].after());
            DoubleExchange exchange{{observed[i-2].to(),observed[i],observed[i+1],observed[i+2],
                                     observed[i+3],observed[j],take}};
            return exchange.plan(root,observed.first(i),other,period,trial);
        } catch (Exhausted) { return {}; }
    }
    return {};
}

std::vector<Move> horse_saw(const Board& b, std::span<const Move> observed,
                            std::span<const Move> trades, Budget& budget) {
    auto chase = detect(observed);
    Trial trial{budget};
    try {
        if (!trades.empty()) {
            auto line = rotate_rooks(b,trades,trial);
            if (!line.empty()) return line;
        }
        if (chase.end) return predict(b,observed,chase,trial);
        auto pair = crossing(b,observed,trial);
        if (!pair.empty()) return pair;
        return knight_chase(b,observed,trial);
    } catch (Exhausted) {
        return {};
    }
}

}  // namespace tsume::search
