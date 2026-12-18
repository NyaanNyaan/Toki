#include "route.hpp"

namespace tsume {
using namespace search;
namespace {
int gap(int a, int b) {
    return std::abs(file(a)-file(b)) + std::abs(rank(a)-rank(b));
}
}

// When the king alternates between adjacent squares a horse can walk
// out along two neighbouring diagonals. Try a reversal at the first
// capture. The inward steps are rechecked on their actual boards.
bool Solver::Impl::HorseShuttle::stairs(Board b, int tip, int prev, Budget& budget) {
    walk.clear();
    walk.push_back(tip);
    for (;;) {
        budget.visit(0);
        int king = b.king[Defend];
        MoveList moves;
        b.generate(Attack,moves);
        Move next{};
        for (Move m : moves) {
            if (m.from()!=tip || distance(tip,m.to())!=1 ||
                gap(m.to(),king)<=gap(tip,king)) continue;
            Board pos = b;
            pos.play(Attack,m);
            MoveList replies;
            pos.generate(Defend,replies);
            Move d = replies.find(Move(king,prev,King,0).code);
            if (!d || d.capture) continue;
            pos.play(Defend,d);
            b = pos;
            next = m;
            break;
        }
        if (!next || walk.size()>=18) return false;
        walk.push_back(tip=next.to());
        prev = king;
        if (next.capture) {
            if (walk.size()<4) return false;
            for (int j=int(walk.size())-2; j>=0; --j) walk.push_back(walk[j]);
            return true;
        }
    }
}

// Can another attacker uncover the next check? Try moving just that
// piece for four checks, capturing one pawn and returning to its start.
// Require the pawn to be replaceable by a legal interposition.
bool Solver::Impl::HorseShuttle::clear(const Board& b, int old, int tip, int from, int sq,
                                       int take, Budget& budget) {
    budget.visit(0);
    const int king = b.king[Defend];
    MoveList moves;
    b.generate(Attack,moves);
    for (Move m : moves) {
        if (m.is_drop() || m.from()==tip || m.promotes() ||
            (sq!=None && m.from()!=sq) || (m.capture && (take!=None || m.capture!=Pawn))) continue;
        int origin = from==None ? m.from() : from;
        int pawn = m.capture ? m.to() : take;
        if (restore.size()==6 && (m.to()!=origin || pawn==None)) continue;
        Board next = b;
        next.play(Attack,m);
        MoveList replies;
        next.generate(Defend,replies);
        Move d = replies.find(Move(king,old,King,0).code);
        if (!d || d.capture) continue;
        restore.push_back(m);
        restore.push_back(d);
        next.play(Defend,d);
        if (restore.size()==8) {
            if (stairs(next,tip,king,budget)) {
                next.generate(Attack,replies);
                Move step = replies.find(Move(tip,walk[1],Horse,0).code);
                next.play(Attack,step);
                next.generate(Defend,replies);
                if (replies.find(Move::drop(Pawn,pawn).code)) {
                    block = pawn;
                    return true;
                }
            }
        } else if ((m.to()!=origin || restore.size()!=4) &&
                   clear(next,king,tip,origin,m.to(),pawn,budget)) return true;
        restore.resize(restore.size()-2);
    }
    return false;
}

void Solver::Impl::HorseShuttle::observe(const Board& root, std::span<const Move> path,
                                         std::vector<Key>& tried, Budget& budget) {
    for (int i=0; i+1<int(path.size()) && tried.size()<64; i+=2) {
        if (!start.empty() && i+10>=int(start.size())) break;
        if (path[i].before!=Horse || path[i+1].before!=King) continue;
        int tip = path[i].to(), old = path[i+1].from(), king = path[i+1].to();
        int next = tip + king - old;
        if (distance(tip,old)<3 || gap(tip,old)<=gap(tip,king) || gap(king,old)!=1 ||
            unsigned(next)>=81 || gap(tip,next)!=1) continue;
        Board pos = root;
        for (int j=0; j<=i+1; ++j) pos.play(Side(j&1),path[j]);
        // After a parallel step the same pawn must be able to block
        // the check again. Reject unrelated horse moves before doing
        // any work that would change the scout's sampling schedule.
        Bits blockers = table::between[next][king] & pos.occupied;
        if (pos.cell[next] || many(blockers) || !(blockers & pos.pieces[Defend][Pawn])) continue;
        Bits horses = pos.pieces[Attack][Bishop] & pos.pieces[Attack][King] & ~bit(tip);
        if (!horses || !number(pos.hand[Defend],Pawn) ||
            distance(first(horses),king)>=distance(tip,old) ||
            std::find(tried.begin(),tried.end(),pos.key)!=tried.end()) continue;
        tried.push_back(pos.key);
        HorseShuttle trial;
        if (!trial.clear(pos,old,tip,None,None,None,budget)) continue;
        trial.companion = first(horses);
        trial.start.assign(path.begin(),path.begin()+i+2);
        trial.start.insert(trial.start.end(),trial.restore.begin(),trial.restore.end());
        *this = std::move(trial);
        return;
    }
}

static void prefer_forced_flight(Board, std::vector<Move>&);

// Find a cooperative continuation from one attacking turn to another.
// Both searches allow only king flights, no promotions and no permanent
// captures. The rook chase can spend pawns throughout the chase. The
// horse circuit opens with a counter-drop and uses more movable pieces.
// Short refutations and easy mates need no such continuation. The
// returned path is only a hint, never an upper bound.
std::vector<Move> Solver::Impl::bridge(const Board& pos, const Board& goal, Circuit circuit) {
    const bool rook = circuit==Circuit::RookChase;
    auto expand = [&](RouteStep current, auto push) {
        const auto& [b,turn,depth,last,prev] = current;
        if (turn==Defend) {
            auto v = raw_value(b,Defend);
            if (!v.solved()) v = scout(b,Defend,0,Strategy::Retry,rook ? 128 : 256,Inf);
            if (v.solved()) return;
        }
        MoveList moves;
        b.generate(turn,moves);
        for (Move m : moves) {
            if (m.promotes() || (turn==Defend && m.before!=King)) continue;
            if (m.capture && (m.capture!=Pawn || b.cell[m.to()]==goal.cell[m.to()])) continue;
            if (m.is_drop() && (m.before!=Pawn || (!rook && depth))) continue;
            if (turn==Attack && !m.is_drop() && m.before!=Rook &&
                (rook ? m.before!=Pawn : distance(m.from(),m.to())>1)) continue;
            push(m);
        }
    };
    auto line = route(pos,goal,rook ? 12'000 : 6'000,96,budget,expand);
    if (!rook) prefer_forced_flight(pos,line);
    return line;
}

// Try a different king flight with the same intervening check
// and the same final square, if the next flight would be forced.
static void prefer_forced_flight(Board b, std::vector<Move>& path) {
    for (int i=0; i<int(path.size()); ++i) {
        if ((i&1) && i+2<int(path.size()) && path[i].before==King &&
            path[i+2].before==King && !path[i].capture && !path[i+2].capture) {
            Board direct = b;
            direct.play(Defend,path[i]);
            direct.play(Attack,path[i+1]);
            MoveList moves;
            direct.generate(Defend,moves);
            if (moves.size>1) {
                b.generate(Defend,moves);
                for (Move d : moves) {
                    if (d==path[i] || d.before!=King || d.capture) continue;
                    Board q = b;
                    q.play(Defend,d);
                    MoveList trial;
                    q.generate(Attack,trial);
                    Move m = trial.find(path[i+1].code);
                    if (!m || m.capture!=path[i+1].capture) continue;
                    q.play(Attack,m);
                    q.generate(Defend,trial);
                    if (trial.size!=1 || trial.begin()->before!=King ||
                        trial.begin()->to()!=path[i+2].to() || trial.begin()->capture) continue;
                    path[i] = d;
                    path[i+2] = *trial.begin();
                    break;
                }
            }
        }
        b.play(Side(i&1),path[i]);
    }
}

std::vector<Move> Solver::Impl::HorseShuttle::extend(Impl& engine, const Board& root,
                                                     int& period) const {
    Board b = root;
    Line out = start;
    const int king = start.back().to();
    const int old = start.back().from();
    for (int i=0; i<int(out.size()); ++i) b.play(Side(i&1),out[i]);
    auto add = [&](Move request) {
        engine.budget.visit(0);
        Side side = Side(out.size()&1);
        MoveList list;
        b.generate(side,list);
        Move m = list.find(request.code);
        if (!m || out.size()>=MaxPly-4) return false;
        b.play(side,m);
        out.push_back(m);
        return true;
    };
    auto append = [&](std::span<const Move> line) {
        for (Move m : line) if (!add(m)) return false;
        return true;
    };
    // The closer horse can move with the king during an excursion
    // and then return. Try to reach both intermediate diagrams.
    int shift = companion+old-king;
    if (shift<0 || shift>=81 || distance(companion,shift)!=1) return {};
    Line first, second;
    for (int i=0; i+2<int(walk.size()); i+=2) {
        auto at = out.size();
        if (!add(Move(walk[i],walk[i+1],Horse,0)) || !add(Move::drop(Pawn,block)))
            return {};
        if (!i) {
            if (b.at(shift) || b.at(old) || !number(b.hand[Attack],Pawn) ||
                b.cell[companion]!=piece(Attack,Horse)) return {};
            Board aim = b;
            aim.play(Defend,Move(king,old,King,0));
            aim.play(Attack,Move(companion,shift,Horse,0));
            aim.give_back(Pawn);
            first = engine.bridge(b,aim,Circuit::TwoHorses);
            if (first.empty()) return {};
        }
        if (!append(first) || !add(Move(walk[i+1],walk[i+2],Horse,0)) ||
            !add(Move(old,king,King,0))) return {};
        if (!i) {
            if (b.at(companion) || b.cell[shift]!=piece(Attack,Horse)) return {};
            Board aim = b;
            aim.play(Attack,Move(shift,companion,Horse,0));
            second = engine.bridge(b,aim,Circuit::TwoHorses);
            if (second.empty()) return {};
        }
        auto repeat = std::span(restore);
        if (i+3==int(walk.size())) repeat = repeat.first(restore.size()-2);
        if (!append(second) || !append(repeat)) return {};
        if (!i) period = int(out.size()-at)/2;
    }
    // After returning with extra material, look for a checking
    // sacrifice followed by a second capture.
    MoveList checks;
    b.generate(Attack,checks);
    for (Move x : checks) {
        if (x.from()!=restore[restore.size()-2].from() || !x.capture) continue;
        Board q = b;
        q.play(Attack,x);
        MoveList replies;
        q.generate(Defend,replies);
        for (Move d : replies) {
            if (d.before!=King || d.to()!=x.to()) continue;
            Board z = q;
            z.play(Defend,d);
            MoveList last;
            z.generate(Attack,last);
            for (Move m : last) {
                if (!m.capture) continue;
                out.insert(out.end(),{x,d,m});
                return out;
            }
        }
    }
    return {};
}

// A rook takes a pawn, the defender interposes a pawn on the vacated
// square and a checking pawn drop drives the king away. With several
// pawns on this ray the same exchange may be possible more than once.
void Solver::Impl::PawnRun::observe(const Board& root, std::span<const Move> path) {
    for (int i=0; i+3<int(path.size()) && i<=24; i+=2) {
        if (!entry.empty() && int(entry.size())<=i+4) break;
        Move take = path[i], block = path[i+1], drop = path[i+2], flight = path[i+3];
        if (take.before!=Rook || take.capture!=Pawn || take.promotes() ||
            block!=Move::drop(Pawn,take.from()) || !drop.is_drop() || drop.before!=Pawn ||
            flight.before!=King || flight.capture) continue;

        Board b = root;
        for (int j=0; j<i; ++j) b.play(Side(j&1),path[j]);
        int from = take.from(), step = (take.to()-from)/distance(from,take.to());
        std::vector<int> row;
        for (int t=from+step; unsigned(t)<81 && distance(t,t-step)==1; t+=step) {
            if (!b.cell[t]) continue;
            if (b.cell[t]!=piece(Defend,Pawn)) break;
            row.push_back(t);
        }
        if (row.size()<3) continue;
        targets = std::move(row);
        entry.assign(path.begin(),path.begin()+i+4);
    }
}

// Try to bring the rook and king back after each capture. Aim for a
// simple circuit first. On later passes propose using up two pawns,
// so that the net reserve decreases by one. The proposed hand is a
// target for the route search only. All actual drops must be legal.
std::vector<Move> Solver::Impl::PawnRun::extend(Impl& engine, const Board& root,
                                                int& period) const {
    const int offset = int(entry.size())-4;
    const int from = entry[offset].from();
    Board b = root;
    std::vector<Move> line(entry.begin(),entry.begin()+offset);
    for (int i=0; i<offset; ++i) b.play(Side(i&1),entry[i]);
    auto add = [&](Move proposal) {
        engine.budget.visit(0);
        Side turn = Side(line.size()&1);
        MoveList moves;
        b.generate(turn,moves);
        Move m = moves.find(proposal.code);
        if (!m || line.size()>=MaxPly-1) return false;
        b.play(turn,m);
        line.push_back(m);
        return true;
    };
    for (int sq : targets) {
        auto at = line.size();
        Board goal = b;
        if (b.cell[sq]!=piece(Defend,Pawn) || b.cell[from]!=piece(Attack,Rook)) return {};
        Move take(from,sq,Rook,Pawn);
        if (!add(take) || !add(entry[offset+1]) || !add(entry[offset+2]) ||
            !add(entry[offset+3])) return {};
        // Turn at the new king file or rank and check again from
        // the original file or rank. Prefer an outward flight and
        // then a return. Use the same procedure for either wing.
        int king = b.king[Defend], home = goal.king[Defend];
        bool horizontal = rank(sq)==rank(from);
        int corner = horizontal ? square(file(sq),rank(king)) : square(file(king),rank(sq));
        int end = horizontal ? square(file(from),rank(king)) : square(file(king),rank(from));
        if (b.cell[corner] || b.cell[end] || !add(Move(sq,corner,Rook,0))) return {};
        MoveList replies;
        b.generate(Defend,replies);
        int best = -MaxPly;
        Move out{}, back{};
        Move check(corner,end,Rook,0);
        for (Move d : replies) {
            if (d.before!=King || d.capture) continue;
            Board q = b;
            q.play(Defend,d);
            MoveList moves;
            q.generate(Attack,moves);
            Move next = moves.find(check.code);
            if (!next) continue;
            q.play(Attack,next);
            q.generate(Defend,moves);
            for (Move f : moves) {
                if (f.before!=King || f.capture) continue;
                int score = 4*distance(home,d.to())-distance(home,f.to());
                if (score>best) {
                    best = score;
                    out = d;
                    back = f;
                }
            }
        }
        if (!out || !add(out) || !add(check) || !add(back)) return {};
        goal.play(Attack,take);
        goal.play(Attack,Move(sq,from,Rook,0));
        if (sq!=targets.front()) {
            if (number(goal.hand[Attack],Pawn)<2) return {};
            goal.give_back(Pawn);
            goal.give_back(Pawn);
        }
        auto route = engine.bridge(b,goal,Circuit::RookChase);
        if (route.empty()) return {};
        for (Move m : route)
            if (!add(m)) return {};
        period = int(line.size()-at)/2;
    }
    return line;
}
}  // namespace tsume
