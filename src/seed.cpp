#include "engine.hpp"

namespace tsume {
using namespace search;

// Prove a set of attacking positions lost together. For each member
// expand the root normally, then allow the defence to return to *any*
// member, possibly with a weaker attacking hand. If any of the members
// really had a mate, a shortest such proof would work without a return.
// No conclusion requires the attacker to follow the supplied line.
void Solver::Impl::seed_escapes(Board b, std::span<const Move> replies) {
    assert(!joint && history.end<0 && replies.size()<MaxPly);
    std::vector<EscapePoint> points;
    points.reserve((replies.size()+1)/2);
    Side turn = Defend;
    MoveList legal;
    for (Move proposed : replies) {
        budget.visit(0,&b);
        b.generate(turn,legal);
        Move m = legal.find(proposed.code);
        if (!m) break; // the difference in promotion may finally matter
        b.play(turn,m);
        if (turn==Defend) points.push_back({b,m});
        turn = other(turn);
    }
    const int size = int(points.size());
    if (!size) return;

    auto start = budget.stats.nodes;
    auto end = start + std::min(384'000'000,4'000'000+500'000*size);
    if (auto cap = budget.limits.nodes)
        end = std::min(end,start+(cap-start)/2);
    int certified = size;
    {
        LineProof group{size-1,size-1,size-1,0};
        struct Restore {
            Impl& e;
            std::unique_ptr<History> old;
            Strategy strategy;
            ~Restore() {
                e.joint = nullptr;
                old->attempts = e.history.attempts;
                e.history = *old;
                e.set_strategy(strategy,strategy==Strategy::Escape ? WideEscape : 0);
            }
        } restore{*this,std::make_unique<History>(history),strategy};
        set_strategy(Strategy::Solve);
        history.reset();
        for (int i=0; i<size; ++i) {
            const auto& pos = points[i].position;
            history.add(i,position_key(pos.key,Attack),pos.hand[Attack]);
        }
        history.avoid_prefix();
        // Put every member in the prefix. No elapsed-time test is
        // appropriate for a disproof at *all* lengths.
        joint = &group;
        for (int i=size-1; i>=0 && budget.stats.nodes<end; --i) {
            Board q = points[i].position;
            q.key ^= history.salt;
            int effort = std::min(32'000'000,int(end-budget.stats.nodes));
            // scout starts by generating all checks. A root table probe
            // here would incorrectly accept the assumption itself.
            if (!scout(q,Attack,0,Strategy::Escape,effort,Inf).nomate()) break;
            if (archive.enabled) audit_escape(q,points);
            if (group.first>=i) certified = i;
        }
        joint = nullptr;
    }
    // Only a closed suffix can enter the ordinary table. Losing an
    // attacking node also proves the preceding legal reply escapes.
    for (int i=size-1; i>=certified; --i) {
        auto& [pos,reply] = points[i];
        if (archive.enabled) checked_escapes.push_back(pos);
        auto v = Value::lose(pos.hand[Attack]);
        save(position_key(pos.key,Attack),v,0,budget.stats.nodes-start);
        pos.undo(Defend,reply);
        v.best = reply.code;
        save(position_key(pos.key,Defend),v,0,budget.stats.nodes-start);
    }
    std::sort(checked_escapes.begin(),checked_escapes.end(),
              [](const Board& a, const Board& b) { return a.key < b.key; });
}

// A checking piece can stay on the same square for hundreds of plies.
// A change in promotion may leave the chase legal but spoil its finish.
void Solver::Impl::try_promotion(Board b, std::span<const Move> line) {
    constexpr int parked = 128;
    if (line.size()<=parked || !line.front().promotes()) return;
    Move moved = line.front();
    for (Move m : line.subspan(1,parked))
        if (m.from()==moved.to() || m.to()==moved.to()) return;
    MoveList checks;
    b.generate(Attack,checks);
    Move other = checks.find(Move(moved.from(),moved.to(),moved.before,moved.capture).code);
    if (!other) return;
    b.play(Attack,other);
    if (raw_value(b,Defend).solved() ||
        scout(b,Defend,0,Strategy::Escape,3'000'000,Inf).solved()) return;
    seed_escapes(b,line.subspan(1));
}

// A long composition often contains many passes through the same squares.
// Use a given suffix as a source of legal move *proposals* in variations.
// Only the ordinary searches below can publish results in the table.
struct Solver::Impl::Guidance {
    Impl& engine;
    std::vector<LinePoint> line;
    // A projection stops at the last knight exchange. Allow a little
    // more work at each possible exit when no finish was supplied.
    bool knight_blocks;
    static constexpr int Probe = 30'000;
    static constexpr int Variation = 16'000'000;
    static constexpr int MinLength = 10;
    static constexpr int Levels = 3;

    int size() const { return int(line.size()); }
    std::uint64_t nodes() const { return engine.budget.stats.nodes; }

    // First exhaust cheap transpositions. Only try to reconstruct a line
    // in a stubborn defence with a substantial part of the hint left.
    void prepare(Board& b, Side turn, int i, int level, std::uint64_t end) {
        if (turn!=Defend || level>=Levels || i+MinLength+2>=size() ||
            nodes()>=end || engine.raw_value(b,turn).solved()) return;
        MoveList replies;
        b.generate(Defend,replies);
        // Leave the ordinary search undisturbed until we have a possible
        // continuation. Share one budget among all trials at this node.
        bool started = false;
        auto trial = [&](const Board& child, Side side, int index) {
            if (!started) {
                int effort = int(std::min<std::uint64_t>(Probe,end-nodes()));
                if (engine.scout(b,turn,0,Strategy::Solve,effort,Inf).solved()) return true;
                end = std::min(end,nodes()+Variation);
                started = true;
            }
            if (nodes()<end) replay(child,side,index,level+1,end);
            return nodes()>=end || engine.raw_value(b,turn).solved();
        };
        for (Move d : replies) {
            if (nodes()>=end) break;
            if (!level && d==line[i].move) continue;
            Board child = b;
            child.play(Defend,d);
            if (engine.raw_value(child,Attack).solved()) continue;
            // A drop and its immediate capture can put a mobile piece
            // back where it was on an earlier pass, gaining material.
            if (d.is_drop()) {
                MoveList checks;
                child.generate(Attack,checks);
                for (Move m : checks) {
                    if (m.to()!=d.to() || nodes()>=end) continue;
                    Board after = child;
                    after.play(Attack,m);
                    if (engine.raw_value(after,Defend).solved()) continue;
                    Hand h = after.hand[Attack];
                    for (int j=i-2; j>=0; j-=2) {
                        const auto& pos = line[j];
                        if (pos.key!=position_key(after.key,Defend) ||
                            pos.hand==h || !covers(h,pos.hand)) continue;
                        if (trial(after,Defend,j)) return;
                        break;
                    }
                }
            }
            // The king can also flee immediately instead of trading
            // pieces first. Look a few pairs ahead for the same move.
            for (int j=i+2; j<=i+6 && j<size(); j+=2) {
                if (d==line[j].move && nodes()<end && !engine.raw_value(child,Attack).solved()
                    && trial(child,Attack,j+1)) return;
            }
        }
    }

    void replay(Board b, Side turn, int i, int level, std::uint64_t end,
                Strategy mode = Strategy::Solve) {
        struct Step { int index; Move move; };
        std::vector<Step> steps;
        auto& legal = engine.frame(0).moves();
        while (i<size() && nodes()<end && !engine.raw_value(b,turn).mate()) {
            engine.budget.visit(0,&b);
            b.generate(turn,legal);
            Move m = legal.find(line[i].move.code);
            if (!m && turn==Defend && i+2<size()) {
                // A blocking piece in the original line may be gone.
                m = legal.find(line[i+2].move.code);
                if (m) i+=2;
            }
            if (!m) break;
            steps.push_back({i++,m});
            b.play(turn,m);
            turn = other(turn);
        }
        if (steps.size()<MinLength && i!=size() && !engine.raw_value(b,turn).mate()) return;
        while (nodes()<end) {
            prepare(b,turn,i,level,end);
            if (nodes()>=end) break;
            if (!engine.raw_value(b,turn).solved() &&
                !engine.scout(b,turn,0,mode,int(end-nodes()),Inf).solved()) break;
            if (steps.empty()) break;
            turn = other(turn);
            i = steps.back().index;
            b.undo(turn,steps.back().move);
            steps.pop_back();
        }
    }

    // Keep the longer pattern search for distant horse manoeuvres
    // and paired horses on a board that started without reserves.
    // A two-square check with just one flight beside the intended
    // block also offers a specific continuation to replay.
    bool prefer_replay(const Board& initial, const Board& b, Side turn, int i) const {
        if (!initial.hand[Attack] && !initial.hand[Defend] && count(b.occupied)>=32 &&
            many(b.pieces[Attack][Bishop] & b.pieces[Attack][King])) return true;
        if (turn!=Defend || i+2>=size()) return false;
        Move check = line[i-1].move;
        int range = distance(b.king[Defend],check.to());
        if (range>=6 && check.after()==Horse) return true;
        if (range!=2 || !line[i].move.is_drop() || line[i+1].move.from()!=check.to())
            return false;
        MoveList replies;
        b.generate(Defend,replies);
        return replies.size==2 && std::any_of(replies.begin(),replies.end(),
                                               [](Move m) { return m.before==King; });
    }

    // A horse can be taken by a pawn on successive passes. A block on
    // a different square sometimes brings a later recapture forward.
    // Try the suffix following that recapture, keeping the actual board
    // (including every pawn skipped in the process) and both hands.
    void pawn_captures(const Board& b, int i) {
        if (i+3>=size() || line[i-1].move.after()!=Horse) return;
        const Move check = line[i-1].move, block = line[i].move;
        const Move take = line[i+1].move, reply = line[i+2].move;
        const bool direct = block.before==Pawn && block.to()==check.to();
        if (!direct && !(block.is_drop() && take.from()==check.to() &&
            take.to()==block.to() && reply.to()==take.to() && reply.before==Pawn)) return;

        auto follow = [&](Board child, Move pawn, int index) {
            child.play(Defend,pawn);
            if (engine.raw_value(child,Attack).solved()) return;
            for (int j=index+2; j<size(); j+=2) {
                if (line[j-1].move==pawn) {
                    index = j;
                    break;
                }
            }
            replay(child,Attack,index,Levels,nodes()+240'000);
        };
        MoveList replies, checks, captures;
        b.generate(Defend,replies);
        for (Move d : replies) {
            if (d==block) continue;
            if (engine.raw_value(b,Defend).solved()) break;
            if (direct) {
                // A pawn can recapture without the recorded promotion.
                if (d.from()==block.from() && d.to()==block.to()) follow(b,d,i+1);
                continue;
            }
            if (!d.is_drop() || d.before!=block.before) continue;
            Board after = b;
            after.play(Defend,d);
            after.generate(Attack,checks);
            Move c = checks.find(Move(take.from(),d.to(),Horse,d.before).code);
            if (!c) continue;
            after.play(Attack,c);
            after.generate(Defend,captures);
            for (Move m : captures)
                if (m.before==Pawn && m.to()==c.to()) follow(after,m,i+3);
        }
    }

    // Defer further drops after three unresolved replies on horse checks.
    static constexpr int Width = 3;

    // After a successful attack, look for an earlier opportunity to
    // check. The king has returned, but one or two more pieces are
    // still on the board. They may be useful or harmful. Skip a circuit
    // only after proving a fresh mate with those pieces in place.
    // Return zero to retire this probe on the first difficult candidate.
    int shortcut(Board& b, int i, std::uint16_t best) {
        if (i<=32) return -1;
        Board q = b;
        for (int j=i-2; j>0 && j>=i-192; j-=2) {
            q.undo(Defend,line[j+1].move);
            q.undo(Attack,line[j].move);
            if (i-j<20 || line[j].move.code==best || q.king[Defend]!=b.king[Defend] ||
                !covers(b.hand[Attack],q.hand[Attack])) continue;
            Bits extra = b.occupied ^ q.occupied;
            if (!extra || (extra&b.occupied) || count(extra)>2) continue;
            Key key = q.key;
            while (extra) {
                int square = pop(extra);
                key ^= table::zobrist[q.cell[square]][square];
            }
            if (key!=b.key) continue;
            auto v = engine.raw_value(q,Attack);
            int effort = knight_blocks ? 650'000 : 600'000;
            if (!v.solved()) v = engine.scout(q,Attack,0,Strategy::Retry,effort,Inf,0,Width);
            if (!v.mate()) return 0;
            b = q;
            return j;
        }
        return -1;
    }

    // A pawn block can send the checking horse back to an earlier
    // point on its diagonal. Prepare the repeated segment with a pawn
    // transferred for each possible return. A win with extra material
    // never proves that the original position is won.
    void horse_returns(const Board& pos, int i) {
        Move check = line[i-1].move;
        const int pawns = number(pos.hand[Defend],Pawn);
        if (!pawns || check.after()!=Horse || distance(check.to(),pos.king[Defend])<3) return;
        MoveList replies, checks;
        pos.generate(Defend,replies);
        int begin = i;
        for (Move d : replies) {
            if (!d.is_drop() || d.before!=Pawn) continue;
            Board child = pos;
            child.play(Defend,d);
            child.generate(Attack,checks);
            for (Move m : checks) {
                if (m.from()!=check.to() || m.to()!=d.to()) continue;
                Key key = position_key(child.key_after(Attack,m),Defend);
                for (int j=i-2; j>0 && j>=i-60; j-=2) {
                    if (line[j].key==key && line[j].hand==pos.hand[Attack]) {
                        begin = std::min(begin,j);
                        break;
                    }
                }
            }
        }
        if (begin==i) return;
        for (int n=pawns; n>0; --n) {
            Board b = pos;
            Side turn = Defend;
            for (int j=i; j>=begin; --j) {
                if (number(b.hand[Defend],Pawn)>=n) {
                    Board copy = b;
                    copy.hand[Defend] -= unit(Pawn)*n;
                    copy.hand[Attack] += unit(Pawn)*n;
                    if (!engine.raw_value(copy,turn).solved())
                        engine.scout(copy,turn,0,Strategy::HorseSaw,12'000,Inf,0,Width);
                }
                turn = other(turn);
                b.undo(turn,line[j-1].move);
            }
        }
    }

    // A repeated sacrifice may be taken by different pieces. A defence
    // from a later lap can make a second operation happen first. Join
    // the two sequences only if every move is legal and playing the
    // postponed moves restores the exact position at the next sacrifice.
    void swap_laps(const Board& b, int i) {
        if (i<2 || i+16>=size()) return;
        Move check = line[i-1].move, main = line[i].move;
        if (!main.capture || main.to()!=check.to()) return;
        MoveList replies, checks, legal;
        b.generate(Defend,replies);
        if (replies.size<2) return;
        int left = 4096;
        for (int j=i+2; j<size()-12 && j<i+180 && left>0; j+=2) {
            if (line[j-1].move!=check || line[j].move==main) continue;
            Move reply = replies.find(line[j].move.code);
            if (!reply || reply.to()!=main.to()) continue;
            Board child = b;
            child.play(Defend,reply);
            child.generate(Attack,checks);
            Move expected = line[j+1].move;
            if (checks.find(expected.code)) continue;
            for (Move first : checks) {
                // The same checking piece can start on a different square.
                if (first.after()!=expected.after() || first.to()!=expected.to()) continue;
                std::vector<Board> path{child};
                auto extend = [&](Move move) {
                    if (--left<0) return false;
                    engine.budget.visit(0,&path.back());
                    Side side = (path.size()&1) ? Attack : Defend;
                    Board q = path.back();
                    q.generate(side,legal);
                    Move m = legal.find(move.code);
                    if (!m) return false;
                    q.play(side,m);
                    path.push_back(q);
                    return true;
                };
                std::vector<std::vector<Board>> paths;
                int at = j;
                while (paths.size()<4 && at+1<size() && line[at].move==reply &&
                       line[at+1].move==expected && left>0) {
                    int next = at+1;
                    while (next<size() && line[next].move!=check) next+=2;
                    if (next>=size() || next-at>180) break;
                    if (at!=j && (!extend(check) || !extend(reply))) break;
                    if (!extend(first)) break;
                    bool found = false;
                    for (int k=at+2; k<=next; ++k) {
                        if ((next-k)%2==0 && line[k].move==first) {
                            auto cut = path.size();
                            int p = i-1;
                            while (p<j-1 && extend(line[p].move)) ++p;
                            if (p==j-1 && position_key(path.back().key,Attack)==line[next].key &&
                                path.back().hand[Attack]==line[next].hand) {
                                paths.push_back(path);
                                found = true;
                            }
                            path.resize(cut);
                        }
                        if (found || k==next || !extend(line[k].move)) break;
                    }
                    if (!found) break;
                    at = next+1;
                }
                if (paths.empty()) continue;
                // Longer delays first. Only solve the common start once.
                int effort = knight_blocks ? 100'000 : 80'000;
                for (int k=int(paths.size())-1; k>=0; --k) {
                    auto& steps = paths[k];
                    int start = k ? int(paths[k-1].size())-(j-i) : 0;
                    int end = start;
                    while (end<int(steps.size()) &&
                           !engine.raw_value(steps[end],(end&1) ? Defend : Attack).mate()) ++end;
                    for (int z=end-1; z>=start; --z) {
                        Side turn = (z&1) ? Defend : Attack;
                        if (!engine.raw_value(steps[z],turn).solved())
                            engine.scout(steps[z],turn,0,Strategy::HorseSaw,effort,Inf,0,Width);
                    }
                }
                return;
            }
        }
    }

    // A played check failed or the projected exchanges have run out.
    // Test earlier positions independently, with a short window on
    // each try. Keep the ordinary solve at the root.
    bool repair(Board b, Side turn, int i, auto& probe_root) {
        bool shortcuts = true;
        auto retreat = [&] {
            --i;
            turn = other(turn);
            b.undo(turn,line[i].move);
        };
        if (!knight_blocks) retreat();
        while (i>0) {
            if (probe_root()) return true;
            auto v = engine.raw_value(b,turn);
            if (i==size() && !v.solved()) {
                // There is no recorded finish beyond the last exchange.
                assert(turn==Attack);
                v = engine.scout(b,turn,0,Strategy::Solve,800'000,Inf);
            }
            auto probe = [&](int effort) {
                return engine.scout(b,turn,0,Strategy::HorseSaw,effort,Inf,0,Width);
            };
            if (!v.solved()) v = probe(Probe);
            if (!v.solved()) {
                if (probe_root()) return true;
                if (turn==Defend) {
                    swap_laps(b,i);
                    variations(b,i,Strategy::HorseSaw);
                    horse_returns(b,i);
                    v = probe(130'000);
                } else v = probe(2'000'000);
            }
            while (shortcuts && turn==Attack && v.mate()) {
                int j = shortcut(b,i,v.best);
                if (j==0) shortcuts = false;
                if (j<=0) break;
                i = j;
                if (probe_root()) return true;
                v = engine.raw_value(b,turn);
            }
            retreat();
        }
        return true;
    }

    bool alternate_capture(int last) const {
        // A sacrifice answered by two different pieces can change the
        // order of two laps. Other broken lines keep the root fallback.
        bool horse = false, alternate = false;
        for (int i=last; i>=2; i-=2) {
            if (!horse && staircase(i)) horse = true;
            if (!alternate && i+16<size() && line[i].move.capture) {
                for (int j=i+2; j<size()-12 && j<i+180; j+=2) {
                    if (line[i-1].move==line[j-1].move && line[j].move.capture &&
                        line[i].move.from()!=line[j].move.from()) {
                        alternate = true;
                        break;
                    }
                }
            }
            if (horse && alternate) return true;
        }
        return false;
    }

    // Use the special estimate only near repeated single-step horse
    // checks and king shuttles, not throughout an entire composition.
    bool staircase(int i) const {
        Move m = line[i-1].move;
        if (m.before!=Horse || distance(m.from(),m.to())!=1) return false;
        int steps = 0, returns = 0;
        for (int j=std::max(0,i-33); j<std::min(size(),i+32); ++j) {
            Move a = line[j].move;
            if (a.before==Horse && distance(a.from(),a.to())==1) ++steps;
            if (j<2 || a.before!=King) continue;
            Move prev = line[j-2].move;
            if (a.to()==prev.from() && a.from()==prev.to()) ++returns;
        }
        return steps>=4 && returns>=4;
    }

    // In a long recorded solution the intended continuation is often
    // still playable after a different block. Spend a small, shared
    // allowance on these proposals. No recursive preparation here.
    void variations(const Board& b, int i, Strategy mode) {
        if (i+MinLength>=size()) return;
        MoveList replies;
        b.generate(Defend,replies);
        const auto end = nodes()+300'000;
        for (Move d : replies) {
            if (d==line[i].move) continue;
            if (nodes()>=end || engine.raw_value(b,Defend).solved()) break;
            Board child = b;
            child.play(Defend,d);
            if (engine.raw_value(child,Attack).solved()) continue;
            const auto stop = std::min(end,nodes()+80'000);
            // A different piece on the intended square, or the same
            // flight/capture two plies early.
            if (d.to()==line[i].move.to())
                replay(child,Attack,i+1,Levels,stop,mode);
            Move next = line[i+2].move;
            if (nodes()<stop && d.before==next.before && d.to()==next.to())
                replay(child,Attack,i+3,Levels,stop,mode);
            if (!d.is_drop() || nodes()>=stop) continue;
            // After a drop and checking capture, try the original
            // defence. Both players keep the real changes of material.
            MoveList checks;
            child.generate(Attack,checks);
            for (Move a : checks) {
                if (nodes()>=stop) break;
                if (a.to()!=d.to()) continue;
                Board after = child;
                after.play(Attack,a);
                if (!engine.raw_value(after,Defend).solved())
                    replay(after,Defend,i,Levels,stop,mode);
            }
        }
    }
};

// Solve each suffix independently in reverse. The line may stop early or
// contain losing checks. Rebuild move metadata from the legal move list.
bool Solver::Impl::seed_line(Board b, Side turn, std::span<const Move> hint, Hint source) {
    if (hint.size()>=MaxPly) throw std::invalid_argument("line too long");
    const bool escape = strategy==Strategy::Escape;
    const Board initial = b;
    const Side first = turn;
    Guidance guide{*this,{},source==Hint::KnightBlocks};
    guide.line.reserve(hint.size());
    auto& legal = frame(0).moves();
    const bool shuttle = source==Hint::HorseShuttle;
    const bool run = source==Hint::PawnRun;
    const bool detailed = source==Hint::Supplied || source==Hint::LongCycle ||
                          source==Hint::RookReturn || source==Hint::LanceFile || shuttle || run;
    int pawn_takes = 0, paired_drops = 0, rook_trades = 0, lance_pairs = 0;
    for (Move candidate : hint) {
        if (!escape) budget.visit(0,&b);
        b.generate(turn,legal);
        Move m = legal.find(candidate.code);
        if (!m) throw std::invalid_argument("illegal hint at ply "+std::to_string(guide.size()+1));
        if (detailed && guide.size()) {
            Move prev = guide.line.back().move;
            if (turn==Defend && m.before==Pawn && m.capture==Horse &&
                m.to()==prev.to() && distance(m.to(),b.king[Defend])>=3) ++pawn_takes;
            if (turn==Attack && m.is_drop() && prev.is_drop() && m.before==prev.before)
                ++paired_drops;
            if (turn==Defend && prev.is_drop() && prev.before==Lance && m.is_drop() &&
                m.before==Lance && m.to()+9==prev.to()) ++lance_pairs;
            if (turn==Defend && m.before==King && m.capture==Dragon &&
                prev.capture==Rook && guide.size()>=7) {
                int n = guide.size();
                Move out = guide.line[n-7].move, back = guide.line[n-3].move;
                if (out.before==Horse && back.before==Horse && back.from()==out.to() &&
                    back.to()==out.from() && guide.line[n-5].move.promotes()) ++rook_trades;
            }
        }
        guide.line.push_back({position_key(b.key,turn),b.hand[Attack],m});
        b.play(turn,m);
        turn = other(turn);
    }
    // A cooperative rejoin can leave a hanging checker. Look for an
    // immediate escape before proving a long suffix that the defender
    // need never enter. Validate the entire hint even on an early hit.
    if (source==Hint::Supplied && !escape && first==Defend && history.end>=0 &&
        !history.verified && !history.prior &&
        scout(initial,first,0,Strategy::Solve,512,Inf).solved()) return true;
    if (source!=Hint::Captures && source!=Hint::Excursion && !guide.knight_blocks &&
        !history.restricted() && turn==Attack &&
        guide.size()>=(escape ? 8 : 128)) {
        Board start = initial;
        if (first==Attack) start.play(Attack,guide.line.front().move);
        seed_escapes(start,hint.subspan(first==Attack ? 1 : 0));
    }
    // A supplied medium-length line can also arrive at a sparse
    // ending. Check sibling replies as we back up the guide before
    // committing the entire search to the first unresolved suffix.
    const bool medium = !escape && source==Hint::Supplied && guide.size()>=48;
    const bool recorded = detailed && (run || guide.size()>=128 || medium);
    int blocks = 0;
    if (recorded && guide.size()>=128) {
        for (int i=first==Attack ? 1 : 2; i+2<guide.size() && blocks<2; i+=2)
            blocks += bishop_block(guide.line,i);
    }
    const bool diagonal = blocks>=2;
    if (diagonal && source==Hint::Supplied && !escape && first==Defend &&
        !history.restricted() && archive.enabled &&
        number(initial.hand[Attack],Rook) && start_diagonal(initial,guide.line))
        return true;
    const bool horse = recorded && turn==Defend && pawn_takes>=2;
    // The near horse returns on every exchange while the far horse
    // changes position. Replaying a suffix from a different diagonal
    // tends to spend most of the search on irrelevant blocks.
    const bool returning = source==Hint::RookReturn ||
        (recorded && rook_trades>=3 && many(initial.pieces[Attack][Bishop]&initial.pieces[Attack][King]));
    const bool along = source==Hint::LanceFile ||
        (recorded && lance_pairs>=6 && horses_and_dragon(initial));
    // With frequent drops of the same kind by both sides, even a small
    // change of reserves can invalidate a long series of checks.
    const bool exchange = 8*paired_drops>=guide.size();
    const bool early = recorded && first==Attack && count(initial.occupied)>=24 &&
                       !initial.hand[Defend] && few_slider_drops(initial);
    const auto start = budget.stats.nodes;
    bool sampled = false;
    auto root_probe = [&] {
        if (sampled || budget.stats.nodes-start<(early ? 1'000'000U : 1'800'000U)) return false;
        sampled = true;
        // A shortcut near the beginning can avoid a very expensive
        // tail. Keep the suffix proofs if this single probe misses.
        if (raw_value(initial,first).solved()) return true;
        if (early) return scout(initial,first,0,Strategy::Retry,DropProbe,Inf).solved();
        bool open = count(initial.occupied)<24;
        return scout(initial,first,0,open ? Strategy::Open : Strategy::Solve,
                     open ? 1'220'000 : 190'000,Inf).solved();
    };
    if (guide.knight_blocks) return guide.repair(b,turn,guide.size(),root_probe);
    auto suffix = [&](Strategy mode, int effort = 0, bool compare = false) {
        assert(strategy==Strategy::Solve);
        struct Reset {
            Impl& e;
            ~Reset() { e.set_strategy(Strategy::Solve); }
        } reset{*this};
        set_strategy(mode,effort);
        if (compare) reply_width = 2;
        if (along) {
            reply_width = 3;
            weigh_flights = true;
        }
        return search_root(b,turn);
    };
    for (int i=guide.size(); i>0; --i) {
        if (recorded) {
            if (root_probe()) return true;
            if (along && turn==Defend && !raw_value(b,turn).solved()) seed_file(b,guide.line,i);
            auto v = raw_value(b,turn);
            const auto retry = turn==Defend && !v.solved() && guide.staircase(i)
                               ? Strategy::HorseSaw : Strategy::Retry;
            if (!v.solved()) {
                if (horse && turn==Defend) guide.pawn_captures(b,i);
                if (!diagonal && !returning && !along &&
                    (horse || guide.prefer_replay(initial,b,turn,i))) {
                    guide.prepare(b,turn,i,0,std::numeric_limits<std::uint64_t>::max());
                    v = search_root(b,turn);
                } else v = scout(b,turn,0,retry,Guidance::Probe,Inf);
            }
            if (!v.solved()) {
                if (root_probe()) return true;
                if (turn==Defend && diagonal) {
                    // Examine sibling blocks before spending a full
                    // search on the reply to the bishop capture.
                    if (bishop_block(guide.line,i-2)) {
                        Board before = b;
                        before.undo(Attack,guide.line[i-1].move);
                        before.undo(Defend,guide.line[i-2].move);
                        seed_diagonal(before,guide.line,i-2);
                    }
                    if (!raw_value(b,turn).solved()) seed_diagonal(b,guide.line,i);
                } else if (turn==Defend && !returning && !along) guide.variations(b,i,retry);
                if (diagonal) {
                    v = raw_value(b,turn);
                    if (!v.solved() && exchange) v = scout(b,turn,0,retry,262'144,Inf);
                    if (!v.solved()) v = suffix(Strategy::Retry);
                } else if ((returning || along) && !exchange) {
                    v = suffix(Strategy::Escape);
                } else if (exchange) {
                    v = raw_value(b,turn);
                    if (!v.solved()) v = scout(b,turn,0,retry,262'144,Inf);
                    if (!v.solved()) v = suffix(Strategy::Escape);
                } else {
                    // After replay stalls at a moving block, compare two
                    // unresolved replies in the ensuing drop searches.
                    // A rook or bishop in reserve can make the extra
                    // branch very wide, so keep those searches narrow.
                    bool compare = retry==Strategy::Retry && turn==Defend &&
                                   i<guide.size() && guide.line[i].move.interposes() &&
                                   !(b.hand[Defend] & (field(Rook)|field(Bishop)));
                    // A whole circuit can separate consecutive horse
                    // steps. Keep the usual short probes, then favour
                    // the staircase in the longer search.
                    v = shuttle ? suffix(Strategy::HorseSaw) : suffix(retry,0,compare);
                }
            }
            // This refutes a continuation, never the initial diagram.
            if (v.nomate()) {
                if (source==Hint::Supplied && guide.alternate_capture(i-(turn==Attack)))
                    return guide.repair(b,turn,i,root_probe);
                return false;
            }
        } else if (source==Hint::Relay) {
            // A sacrificial check often gives the king a choice of
            // flights. Try to refute it before following the pattern.
            if (!raw_value(b,turn).solved()) suffix(Strategy::Escape,LongEscape);
        } else if (source==Hint::Exhaustion || source==Hint::Excursion) {
            // A change of material can break the pattern. Search for
            // new continuations in the actual position.
            if (!raw_value(b,turn).solved())
                suffix(source==Hint::Exhaustion ? Strategy::Open : Strategy::Retry);
        } else {
            if (!escape) guide.prepare(b,turn,i,0,std::numeric_limits<std::uint64_t>::max());
            search_root(b,turn);
        }
        turn = other(turn);
        b.undo(turn,guide.line[i-1].move);
    }
    return true;
}
}  // namespace tsume
