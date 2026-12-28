#include "engine.hpp"
#include "diagrams.hpp"
#include "order.hpp"
#include <exception>

namespace tsume {
using namespace search;
namespace {
bool promotion_choice(Move a, Move b) {
    return promotable(a.before) && !a.is_drop() &&
           a.from() == b.from() && a.to() == b.to() && a.promotes() != b.promotes();
}

// Classification depends only on the current board. Reusing a proof
// additionally requires that reflection preserve the forbidden prefix.
bool fixed_file(std::span<const Move> prefix) {
    return std::all_of(prefix.begin(),prefix.end(),[](Move m) { return m==m.mirrored(); });
}

bool separate_sources(Move a, Move b) {
    return a.from()!=b.from() && a.mirrored().from()!=b.from();
}

// Compare plies, not material or the length of a raw DFPN proof.
// This exemption is directional: omitting promotion must cost time.
bool longer_twin(Move main, int plies, const Notice& other) {
    return main.promotes() && promotion_choice(main,other.move) && other.length>plies;
}

bool slider_choices(Move a, Move b) {
    if (a.to()==b.to() || a.after()!=b.after()) return false;
    int p = a.after();
    return p==Lance || raw(p)==Bishop || raw(p)==Rook;
}

bool same_ray(Move a, Move b, int king) {
    if (!slider_choices(a,b)) return false;
    return (table::between[king][a.to()] & bit(b.to())) ||
           (table::between[king][b.to()] & bit(a.to()));
}

bool placement_choice(Move a, Move b, int king) {
    return a.from()==b.from() && same_ray(a,b,king);
}

// A changed capture can alter the legal drops later in the line.
// A legal guide is used solely for ordering a fresh proof search.
bool replayable(Board pos, Side turn, std::span<const Move> line) {
    for (Move hint : line) {
        MoveList list;
        pos.generate(turn,list);
        Move step = list.find(hint.code);
        if (!step) return false;
        pos.play(turn,step);
        turn = other(turn);
    }
    return true;
}

// A free capture from farther back can return to any nearer placement.
// Keep unrelated checks in their original slots.
void near_first(MoveList& moves, Move chosen, int king) {
    for (auto p=moves.begin(); p!=moves.end(); ++p) {
        if (!placement_choice(chosen,*p,king)) continue;
        for (auto q=p+1; q!=moves.end(); ++q)
            if (placement_choice(chosen,*q,king) && distance(king,q->to())<distance(king,p->to()))
                std::iter_swap(p,q);
    }
}

// Both placements must give check themselves. Moving the same piece
// to uncover two checks by a different piece does not qualify.
bool different_rays(const Board& a, Move x, const Board& b, Move y) {
    return x.from()==y.from() && slider_choices(x,y) && !same_ray(x,y,a.king[Defend]) &&
           (a.checkers(Defend)&bit(x.to())) && (b.checkers(Defend)&bit(y.to()));
}

using order::permutation;
}  // namespace

// One common optimal path suffices for a promotion choice, a single
// change of distance, or two checks followed by identical moves. A
// second change of distance can require matching both trees. Once the
// boards coincide the remaining optimal continuations are identical.
bool Solver::Impl::same_continuation(Board& a, Board& b, Side turn, int value, int ply,
                                      Continuation rule, Notice* pair) {
    if (same_position(a,b)) {
        if (pair) pair->common_finish = false;
        return true;
    }
    if (value<=0) {
        if (rule==Continuation::Join || rule==Continuation::JoinAll) return false;
        if (pair) pair->common_finish = true;
        return true;
    }
    budget.visit(ply,&b);
    auto follow = [&](Move x, Move y, Continuation next) {
        if (pair) {
            pair->continuation.push_back(x);
            pair->main_line.push_back(y);
        }
        a.play(turn,x);
        b.play(turn,y);
        bool same = same_continuation(a,b,other(turn),value-2,ply+1,next,pair);
        a.undo(turn,x);
        b.undo(turn,y);
        // Keep a single witness when checking all ties. Discard partial
        // paths after a failed match, including any deeper witness.
        if (pair && same) pair = nullptr;
        if (pair) {
            pair->continuation.resize(ply+1);
            pair->main_line.resize(ply+1);
        }
        return same;
    };
    // A silver can promote now or on its next move. The latter move
    // must have the same endpoints and leave the same piece on the board.
    auto delayed = [](Move x, Move y) {
        return !x.is_drop() && x.from()==y.from() && x.to()==y.to() && x.after()==y.after();
    };
    // A displaced slider can change the opponent's legal replies, but
    // cannot give the opponent a different source for a matching move.
    // If the moving side occupies the same squares, intersect its moves
    // before scoring them. The next ply still checks for a second change
    // of distance, which can require all optimal continuations.
    const bool strict = rule==Continuation::SameMoves;
    if (strict || (rule==Continuation::CommonPath && a.side[turn]==b.side[turn])) {
        auto choices = [&](Board& pos) {
            auto& list = frame(0).moves();
            window_moves(pos,turn,list);
            return std::vector<Move>(list.begin(),list.end());
        };
        auto tied = [&](Board& pos, Move m) {
            // As in optimal_moves, the exact parent proves one inequality.
            pos.play(turn,m);
            bool ok = turn==Attack ? can(pos,Defend,value-2,0) : !can(pos,Attack,value-3,0);
            pos.undo(turn,m);
            return ok && (turn==Attack || !futile(pos,m,value));
        };
        auto ma = choices(a), mb = choices(b);
        // Try identical USI moves first. For a general choice of check
        // the moving piece must match as well. The captured man may differ.
        for (int pass=0; pass<(strict ? 1 : 2); ++pass) {
            for (Move x : ma) for (Move y : mb) {
                if (!pass) {
                    if (x!=y || (strict && x.before!=y.before)) continue;
                } else if (x==y || !delayed(x,y)) continue;
                if ((ma.size()>1 && !tied(a,x)) || (mb.size()>1 && !tied(b,y))) continue;
                if (follow(x,y,rule)) return true;
            }
        }
        return false;
    }
    // A displaced slider can require knowing all ties, including a
    // promotion twin, so retain full sets for the placement rules.
    auto ma = optimal_moves(a,turn,value), mb = optimal_moves(b,turn,value);
    if (ma.empty() || mb.empty()) return false;
    const bool final_check = turn==Attack && value==score(1);
    // Across different checking directions require actual convergence
    // on every optimal path, even if a common final move is available.
    const bool one_finish = final_check && rule!=Continuation::JoinAll;
    // A slider placed on two different squares can later make the same
    // move in Japanese notation. Match its two sources only while they
    // are precisely the unmatched pieces on the two boards.
    Bits only_a = a.side[turn] & ~b.side[turn], only_b = b.side[turn] & ~a.side[turn];
    // One branch can still have both promotion choices on a subsequent
    // move while the other already promoted. Compare sets of continuations,
    // allowing more than one move to lead to the same continuation.
    auto has_twin = [](Move m, const std::vector<Move>& optimal) {
        return std::any_of(optimal.begin(),optimal.end(),[&](Move other) {
            return promotion_choice(m,other);
        });
    };
    auto same_move = [&](Move x, Move y) {
        if (x==y || delayed(x,y)) return true;
        if (x.is_drop() || y.is_drop() || x.before!=y.before ||
            only_a!=bit(x.from()) || only_b!=bit(y.from())) return false;
        // In 風神 the dragon can choose its distance twice in succession.
        // A second change of destination is allowed on the same ray from
        // the king, but then the positions must actually coincide later.
        if (x.to()!=y.to())
            return turn==Attack && !final_check && a.king[Defend]==b.king[Defend] &&
                   same_ray(x,y,a.king[Defend]);
        // Only one of two slider placements may lie in the promotion
        // zone. Allow the extra promotion only when its twin is also
        // optimal. Both still have to match the entire continuation.
        return x.promotes()==y.promotes() || has_twin(x,ma) || has_twin(y,mb);
    };
    // A second choice of distance (風神) requires full correspondence
    // even if one shared destination could immediately join the lines.
    // Keep the two promotion choices of a relocated piece together too.
    if (rule==Continuation::CommonPath && turn==Attack && !final_check && only_a && only_b) {
        for (Move x : ma) for (Move y : mb) {
            if (!same_move(x,y) || x.is_drop() || y.is_drop() ||
                only_a!=bit(x.from()) || only_b!=bit(y.from())) continue;
            if (x.to()!=y.to() || has_twin(x,ma) || has_twin(y,mb))
                rule = Continuation::CommonFinish;
        }
    }
    const bool one_path = rule==Continuation::CommonPath;
    // Prefer a literally identical last move in a witness. In Zukou 98
    // several pairs can also move the two dragons to the same square.
    // The identical move shows why the remaining difference is allowed.
    if (pair && one_finish && (one_path || rule==Continuation::CommonFinish)) {
        auto it = std::find_first_of(ma.begin(),ma.end(),mb.begin(),mb.end());
        if (it!=ma.end()) {
            std::iter_swap(mb.begin(),std::find(mb.begin(),mb.end(),*it));
            std::iter_swap(ma.begin(),it);
        }
    }
    // Match equal destinations first. They often give identical boards
    // immediately. Next try covering two unmatched moves at a time.
    std::vector<bool> matched(ma.size()+mb.size());
    std::size_t remaining = matched.size();
    int passes = turn==Attack && !final_check && only_a && only_b ? 3 : 1;
    for (int pass=0; pass<passes; ++pass) {
        for (std::size_t i=0; i<ma.size(); ++i) {
            Move x = ma[i];
            for (std::size_t j=0; j<mb.size(); ++j) {
                Move y = mb[j];
                std::size_t k = ma.size()+j;
                bool different = x.to()!=y.to();
                if (different!=(pass!=0) || (matched[i] && matched[k]) ||
                    (pass==1 && (matched[i] || matched[k])) || !same_move(x,y)) continue;
                if (!pair && one_finish && (one_path || rule==Continuation::CommonFinish)) return true;
                auto next = different && rule==Continuation::CommonFinish ? Continuation::Join : rule;
                if (follow(x,y,next)) {
                    if (one_path) return true;
                    remaining -= !matched[i] + !matched[k];
                    matched[i] = matched[k] = true;
                    if (!remaining || one_finish) return true;
                }
            }
            if (pass+1==passes && !matched[i] && !one_finish && !one_path) return false;
        }
    }
    return false;
}

bool Solver::Impl::same_choices(Board& first, Board& second, int value, Move main,
                                Notice* witness, Continuation rule) {
    // Compare each pair directly. Two placements may each match a third
    // using different paths and have no optimal continuation in common.
    if (!witness) return same_continuation(first,second,Defend,value,0,rule);
    // A failed comparison (or an interrupted trial after a drop)
    // must not leave a partial witness attached to a later finding.
    Notice pair = *witness;
    pair.main_line = {main};
    if (!same_continuation(first,second,Defend,value,0,rule,&pair)) return false;
    *witness = std::move(pair);
    return true;
}

bool Solver::Impl::equivalent(Board first, Board second, int expected, Move main, Notice* witness) {
    for (Board* b : {&first,&second}) {
        if (!can(*b,Defend,expected,0) || can(*b,Defend,expected-1,0)) return false;
    }
    return same_choices(first,second,expected,main,witness);
}

bool Solver::Impl::thematic_choice(Board branch, Board main, Move chosen, int expected,
                                    bool scores_known, Notice& event) {
    // Never relax a failed comparison of a promotion pair or repeated
    // placements by trying a different rule on exactly the same pair.
    if (expected<=0 || promotion_choice(chosen,event.move) ||
        placement_choice(chosen,event.move,main.king[Defend])) return false;
    if (!scores_known) {
        // The alternative has been minimised with its own prefix. Check
        // the intended move in the same game before comparing the ties.
        if (!can(main,Defend,expected,0) || can(main,Defend,expected-1,0)) return false;
    }
    if (different_rays(branch,event.move,main,chosen) &&
        same_choices(branch,main,expected,chosen,&event,Continuation::JoinAll)) {
        event.kind = Finding::ThematicPlacement;
        return true;
    }
    if (!same_choices(branch,main,expected,chosen,&event,Continuation::SameMoves)) return false;
    event.kind = Finding::MoveChoice;
    return true;
}

void Solver::Impl::longer_nonpromotion(Board branch, int value, Notice& event, bool explain) {
    event.kind = Finding::LongerNonpromotion;
    if (!explain) return;
    Result line;
    exact_line(branch,Defend,value,line);
    event.continuation.insert(event.continuation.end(),line.pv.begin(),line.pv.end());
}

// Try a changed first placement or two exchanged check/reply pairs.
// This is a sufficient test for a short, equally good prefix on a
// previously verified line. Failure always falls back to normal search.
struct Solver::Impl::Alignment {
    Impl& e;
    std::span<const Move> line;
    std::vector<Board> positions;
    std::vector<Move> moves;

    // Only the chosen slider may differ until it moves to the same
    // destination. Captures, a changed hand or another displaced piece
    // need the full continuation comparison.
    static bool displaced(const Board& a, int x, const Board& b, int y) {
        if (a.hand[Attack]!=b.hand[Attack] || a.hand[Defend]!=b.hand[Defend] ||
            !(a.side[Attack]&bit(x)) || a.cell[x]!=b.cell[y] ||
            b.cell[x] || a.cell[y]) return false;
        for (int s=0; s<81; ++s)
            if (s!=x && s!=y && a.cell[s]!=b.cell[s]) return false;
        return true;
    }

    bool prepare(Board b, Move first, bool placement) {
        Board original = b;
        positions.push_back(b);
        for (int i=0; i<(placement ? 12 : 4); ++i) {
            Side turn = Side(i&1);
            Move m = placement ? line[i] : line[(i+2)%4];
            if (!i) m = first;
            else if (placement && turn==Attack && m.from()==line[0].to())
                m = Move(first.to(),m.to(),m.before,m.capture,m.promotes());
            MoveList legal;
            b.generate(turn,legal);
            m = legal.find(m.code);
            if (!m) return false;
            if (!i && placement && !placement_choice(line[0],m,b.king[Defend])) return false;
            b.play(turn,m);
            if (e.history.banned(position_key(b.key,other(turn)),b.hand[Attack])) return false;
            for (int j=(i+1)%2; j<i; j+=2)
                if (same_position(b,positions[j])) return false;
            original.play(turn,line[i]);
            moves.push_back(m);
            positions.push_back(b);
            if (same_position(b,original)) return true;
            if (placement && !displaced(b,first.to(),original,line[0].to())) return false;
        }
        return false;
    }

    // Keep the search for a legal proof separate from the table that
    // can stop on reaching a scored suffix. Only export real upper
    // bounds for the exact hand and the same banned positions.
    void seed() {
        History& h = e.history;
        struct Restore {
            History& h;
            Key salt;
            int verified;
            ~Restore() { h.salt = salt; h.verified = verified; }
        } restore{h,h.salt,h.verified};
        h.verified = 0;
        h.salt = -++h.attempts*History::multiplier;
        Key change = h.salt^restore.salt;
        Board b = positions[1];
        b.key ^= change;
        auto guide = moves;
        guide.insert(guide.end(),line.begin()+moves.size(),line.end());
        e.seed_line(b,Defend,std::span(guide).subspan(1));
        if (!e.search_root(b,Defend).mate()) return;
        for (std::size_t i=1; i<moves.size(); i+=2) {
            const auto& pos = positions[i];
            MoveList replies;
            pos.generate(Defend,replies);
            for (Move m : replies) {
                auto key = position_key(pos.key_after(Defend,m),Attack);
                Hand hand = pos.hand[Attack];
                auto v = e.probe(key^change,hand,0);
                if (v.mate() && v.len<MaxPly)
                    e.store_limit(key,hand,score(v.len),Value::win(0,score(v.len)+1,v.best),65535);
            }
        }
    }

    // At each defence require *every* other reply to lose strictly
    // earlier (or with surplus). Rejoining the verified suffix gives
    // an upper bound along the remaining path. A lower score anywhere
    // on that path would now improve the verified starting position.
    // Thus every chosen defence is effective, even when it is a drop.
    bool forced() {
        for (int i=1; i<int(moves.size()); i+=2) {
            MoveList replies;
            const auto& pos = positions[i];
            pos.generate(Defend,replies);
            for (Move reply : replies) {
                if (reply==moves[i]) continue;
                Board next = pos;
                next.play(Defend,reply);
                if (!e.can(next,Attack,score(int(line.size())-i)-3,0)) return false;
            }
        }
        return true;
    }

    // The common-path rule cannot skip a second choice of distance or
    // an overlapping promotion choice. Exclude any other optimal check
    // by either displaced man before accepting this shortcut.
    bool single_placement() {
        Board original = positions.front();
        for (int i=1; i<int(moves.size()); ++i) {
            original.play(Side((i-1)&1),line[i-1]);
            if (i&1) continue;
            auto unique = [&](const Board& pos, int from, Move chosen) {
                MoveList checks;
                pos.generate(Attack,checks);
                for (Move m : checks) {
                    if (m.from()!=from || m==chosen) continue;
                    Board next = pos;
                    next.play(Attack,m);
                    if (e.can(next,Defend,score(int(line.size())-i-1),0)) return false;
                }
                return true;
            };
            if (!unique(original,line[0].to(),line[i]) ||
                !unique(positions[i],moves[0].to(),moves[i])) return false;
        }
        return true;
    }

    // The guide may begin with either a displaced or a delayed drop.
    // Use the independent search only in an unmodified, unrestricted
    // position. The caller has the matching lower bound from check.
    bool fit_diagonal(Board after, std::span<const Move> guide,
                      std::vector<Move>* earlier_replies = nullptr) {
        if (e.rules==Rules::Legal || e.history.end>=0 || e.history.prior ||
            e.history.watch || e.checking_retraces || e.joint ||
            !e.retraced.empty() || e.table.maximum*sizeof(Bucket)>(512u<<20)) return false;
        const int value = score(int(line.size())-1);
        if (!e.repair_strategy(after,guide,value,1,0,earlier_replies)) return false;
        e.store_exact(after,Defend,value,0);
        return true;
    }

    // A common optimal reply and capture suffice for a single change
    // of distance. The block must actually resist optimally and be
    // effective in the new position. The proof of the upper bound
    // still has to account for *all* replies to the farther drop.
    bool distant_diagonal(Board b, Move first) {
        if (line.size()<128 || !first.is_drop() || first.before!=Bishop ||
            !line[1].is_drop() || line[1].before!=Pawn || line[3].before!=Tokin ||
            !prepare(b,first,true) || moves.size()!=3) return false;
        bool success = false;
        e.try_nodes(26'000'000,[&] {
            auto guide = moves;
            guide.insert(guide.end(),line.begin()+3,line.end());
            if (!fit_diagonal(positions[1],guide)) return;
            // After the capture the two positions are identical. Check
            // whether another check after the drop can do better.
            const int value = score(int(line.size())-1);
            MoveList checks;
            positions[2].generate(Attack,checks);
            for (Move check : checks) {
                if (check==moves[2]) continue;
                Board after = positions[2];
                after.play(Attack,check);
                if (e.can(after,Defend,value-5,0)) return;
            }
            e.store_exact(positions[2],Attack,value-2,moves[2].code);
            Board after = positions[1];
            success = !e.futile(after,moves[1],value) && single_placement();
        });
        return success;
    }

    // Try the second check before the first, taking a block on the
    // diagonal before playing the delayed pair. A more distant bishop
    // can have the same capture. This supplies a *guide* only. Every
    // legal reply to the new first move must still fit the window.
    bool diagonal_first(Board b, Move first, std::vector<Move>* earlier_replies) {
        if (line.size()<128 || !first.is_drop() || first.before!=Bishop ||
            !line[2].is_drop() || line[2].before!=Bishop ||
            !line[3].is_drop() || line[3].before!=Pawn ||
            line[4].from()!=line[2].to() || line[4].to()!=line[3].to() ||
            line[5].before!=Tokin || line[5].to()!=line[4].to()) return false;
        if (first!=line[2] && !(table::between[b.king[Defend]][first.to()] & bit(line[2].to())))
            return false;
        Board original = b;
        std::vector<Move> guide(line.begin(),line.end());
        std::rotate(guide.begin(),guide.begin()+2,guide.begin()+6);
        guide[0] = first;
        guide[2] = Move(first.to(),line[4].to(),Bishop,line[4].capture,line[4].promotes());
        Board after;
        for (int i=0; i<6; ++i) {
            Side side = Side(i&1);
            MoveList legal;
            b.generate(side,legal);
            guide[i] = legal.find(guide[i].code);
            if (!guide[i]) return false;
            b.play(side,guide[i]);
            original.play(side,line[i]);
            if (!i) after = b;
        }
        if (!same_position(b,original)) return false;
        bool fits = false;
        e.try_nodes(318'000'000,[&] { fits = fit_diagonal(after,guide,earlier_replies); });
        return fits;
    }

    bool prove(Board start, Move m, bool placement) {
        if (line.size()<96 || e.history.remaining()!=int(line.size()) ||
            e.rules==Rules::Legal || !e.retraced.empty() || e.joint ||
            !prepare(start,m,placement)) return false;
        bool success = false;
        e.try_nodes(7'000'000,[&] {
            struct Reset {
                bool& flag;
                bool saved;
                ~Reset() { flag = saved; }
            } reset{e.direct_window,e.direct_window};
            e.direct_window = true;
            bool fits = false;
            if (!e.try_nodes(80'000,[&] { fits = forced(); })) {
                e.direct_window = false;
                seed();
                e.direct_window = true;
                fits = forced();
            }
            if (!fits) return;
            for (int i=1; i<int(moves.size()); ++i)
                e.store_exact(positions[i],Side(i&1),score(int(line.size())-i),moves[i].code);
            success = !placement || single_placement();
        });
        return success;
    }
};

// Once a long line has been checked, most unsuccessful checks are
// cheaper to eliminate by a permanent escape or a late return than
// by searching a window hundreds of plies deep.
std::vector<Move> Solver::Impl::rejoin_moves(Board& b, Side turn, int value) {
    if (turn==Defend && value>=64 && (history.remaining() || (history.verified && !history.restricted()))) {
        // The value is exact. If every reply except one already loses
        // strictly earlier, that last reply must be tied and effective.
        MoveList replies;
        window_moves(b,Defend,replies);
        Move only{};
        for (Move m : replies) {
            auto k = position_key(b.key_after(Defend,m),Attack);
            if (at_limit(k,b.hand[Attack],Attack,value-3,1,1).mate()) continue;
            if (only) { only = {}; break; }
            only = m;
        }
        if (only) return {only};
    }
    if (turn!=Attack || value<64 || !history.remaining())
        return optimal_moves(b,turn,value);
    MoveList list;
    generate(b,Attack,list);
    if (list.size==1) return {list.moves[0]};
    std::vector<Move> result;
    const int limit = value-2;
    for (Move m : list) {
        b.play(turn,m);
        Value window = at_limit(position_key(b.key,Defend),b.hand[Attack],Defend,limit,1,1);
        bool tied = window.mate();
        // A detour can offer another, slightly longer mate. The exact
        // window of the current rejoin often excludes it using the
        // bounds already proved along the line. Try that window before
        // looking for a permanent escape. A stop can skip undo().
        Board copy = b;
        if (!window.solved() &&
            !try_nodes(262'144,[&] { tied = can(copy,Defend,limit,0); })) {
            auto proof = raw_value(b,Defend);
            if (!proof.solved() && escapes(b,0,100'000)) proof = Value::lose(0);
            if (!proof.solved()) proof = scout(b,Defend,0,LongEscape,Inf);
            if (!proof.nomate() && ((proof.mate() && score(proof.len)<=limit) ||
                                     !beyond_line(b,limit)))
                tied = can(b,Defend,limit,0);
        }
        b.undo(turn,m);
        if (tied) result.push_back(m);
    }
    return result;
}

// A tied promotion or king route can occur on both sides of a
// permutation. Consume the other side's actual move codes, with
// multiplicity and colour. Regenerate the moves because the piece
// captured by a move can depend on the order.
bool Solver::Impl::tied_order(Board b, const Board& goal, int value, std::span<const Move> main,
                               std::span<const Move> route, std::vector<Move>& witness) {
    std::vector<Move> available(route.begin(),route.end());
    auto index = [&](Side side, Move m) {
        for (int i=int(side); i<int(available.size()); i+=2)
            if (available[i]==m) return i;
        return -1;
    };
    auto visit = [&](auto&& self, Side turn, int left) -> bool {
        const int ply = int(witness.size());
        if (ply==int(main.size())) return same_position(b,goal);
        if (left<=0) return false;
        budget.visit(ply,&b);
        auto& list = frame(0).moves();
        window_moves(b,turn,list);
        std::vector<Move> choices;
        for (Move m : list) {
            if (index(turn,m)<0) continue;
            choices.push_back(m);
            if (m==main[ply]) std::swap(choices.front(),choices.back());
        }
        for (Move m : choices) {
            if (turn==Defend && futile(b,m,left)) continue;
            b.play(turn,m);
            bool tied = turn==Attack ? can(b,Defend,left-2,0) : !can(b,Attack,left-3,0);
            if (tied) {
                int i = index(turn,m);
                available[i] = {};
                witness.push_back(m);
                if (self(self,other(turn),left-2)) return true;
                witness.pop_back();
                available[i] = m;
            }
            b.undo(turn,m);
        }
        return false;
    };
    auto try_first = [&](Move m) {
        int i = index(Attack,m);
        if (i<0) return false;
        // Evaluate both choices under the same prefix, even in a draft.
        Board original = b;
        b.play(Attack,m);
        bool eligible;
        if (m==main.front()) eligible = can(b,Defend,value,0) && !can(b,Defend,value-1,0);
        else {
            // Prove the exemption on this exact pair. A chain of
            // compatible placements need not itself be compatible.
            original.play(Attack,main.front());
            eligible = equivalent(b,original,value);
        }
        if (eligible) {
            available[i] = {};
            witness.push_back(m);
            if (visit(visit,Defend,value)) return true;
            witness.clear();
            available[i] = m;
        }
        b.undo(Attack,m);
        return false;
    };
    if (try_first(main.front())) return true;
    MoveList moves;
    window_moves(b,Attack,moves);
    for (Move m : moves)
        if ((promotion_choice(main.front(),m) || placement_choice(main.front(),m,b.king[Defend])) &&
            try_first(m)) return true;
    return false;
}

namespace {
// A key locates a candidate. Compare the full position, omitting only
// redundant bitboards. In a single route the ply determines the turn.
struct TaggedDiagram {
    Diagram position;
    int tag = 0;
    bool matches(const Board& b, int id) const {
        return tag==id && position==Diagram::pack(b);
    }
    void assign(const Board& b, int id) {
        tag = id;
        position = Diagram::pack(b);
    }
};
} // namespace

// Two deviations at different points of a long line can lead to the
// same position with the same score. Share the complete set of tied
// moves only in an unrestricted comparison on this one verified line.
// The matching prefix, endpoint and path count remain per-deviation.
struct Solver::Impl::TiedMoves {
    static constexpr int slots = 32768;
    struct Entry : TaggedDiagram {
        std::uint64_t work = 0;
        Move list[8];
        int count;
    };
    std::unique_ptr<Entry[]> table;
    std::vector<Move> get(Impl& e, Board& b, Side turn, int value) {
        assert(value>0 && !e.history.restricted() && e.history.verified && !e.joint &&
               e.rules!=Rules::Legal && !e.checking_retraces && e.retraced.empty());
        if (!table) table = std::make_unique<Entry[]>(slots);
        auto index = Bounds::index(position_key(b.key,turn),b.hand[Attack]);
        auto& item = table[index & (slots-1)];
        int id = 2*value+int(turn);
        if (item.matches(b,id)) return {item.list,item.list+item.count};
        auto start = e.budget.stats.nodes;
        auto moves = e.rejoin_moves(b,turn,value);
        auto cost = e.budget.stats.nodes-start;
        if (cost>item.work && moves.size()<=std::size(item.list)) {
            item.assign(b,id);
            item.work = cost;
            item.count = int(moves.size());
            std::copy(moves.begin(),moves.end(),item.list);
        }
        return moves;
    }
};

// A single cooperative path back to the intended line cannot establish
// a thematic exception. Explore every tied optimum up to the first join
// on each path. Retain the full counterexample if any path never joins.
bool Solver::Impl::rejoins(Board pos, std::span<const Move> line, int at, int value, Notice& event,
                            bool same_score, TiedMoves* shared) {
    Board start = pos;
    start.undo(Attack,event.move);
    std::vector<Move> route{event.move};
    std::vector<Move> witness;
    // A position by itself does not tell us whether the earlier moves
    // can be reordered. After proving an optimal main prefix with the
    // same moves and endpoint, every tied continuation can be played
    // on both sides. Only then can different paths share the tail.
    struct Verified : TaggedDiagram {
        std::uint64_t paths = 0;
    };
    const int remaining = int(line.size())-at;
    // Routes removing a set of pieces in different orders meet frequently.
    const int slots = remaining>=256 ? 65536 : remaining>=128 ? 8192 : 2048;
    std::unique_ptr<Verified[]> proved;
    std::vector<Move> paired;
    // A delayed check may precede a capture in one optimal line and
    // follow it in another. Retain the actual matching sequence, so
    // the second visit can test the new order against that witness.
    // A shared board alone does not establish a permutation.
    struct Prefix : TaggedDiagram { std::vector<Move> witness; };
    std::vector<Prefix> prefixes;
    auto add_paths = [&](std::uint64_t count) {
        if (count>std::numeric_limits<std::uint64_t>::max()-event.rejoin_paths)
            throw Stop{"rejoin path count"};
        event.rejoin_paths += count;
    };
    auto match = [&](const Board& b, Side turn) {
        int j = history.find(position_key(b.key^history.salt,turn),b.hand[Attack],int(line.size()));
        if (j<=at || int(route.size())<j-at) return -1;
        if (same_score && value-score(int(route.size())-1)!=score(int(line.size())-j)) return -1;
        Board reference = start;
        for (int i=at; i<j; ++i) reference.play(Side((i-at)&1),line[i]);
        if (!same_position(b,reference)) return -1;
        witness.clear();
        auto main = line.subspan(at,j-at);
        if (route.size()>main.size() || permutation(main,route)) return j;
        if (!paired.empty()) {
            witness = paired;
            witness.insert(witness.end(),route.begin()+paired.size(),route.end());
            return j;
        }
        return tied_order(start,b,value,main,route,witness) ? j : -1;
    };
    // One optimal line that fails to rejoin is a sufficient counterexample.
    // On an open board with many checking drops, look for one before
    // paying for *all* equally good checks. A join still needs the proof.
    if (count(pos.occupied)<24 && value<=128) {
        Board b = pos;
        Side turn = Defend;
        for (int left=value; match(b,turn)<0; left-=2) {
            if (left<=0) {
                event.continuation = std::move(route);
                return false;
            }
            Move m = principal(b,turn,left,0);
            route.push_back(m);
            b.play(turn,m);
            turn = other(turn);
        }
        route.resize(1);
    }
    auto visit = [&](auto&& self, Side turn, int left) -> bool {
        int n = int(route.size());
        budget.visit(n,&pos);
        if (int j=match(pos,turn); j>at) {
            if (!event.rejoin_paths || n<int(event.continuation.size()) ||
                (n==int(event.continuation.size()) && event.main_line.empty() && !witness.empty())) {
                event.rejoin_to = j+1;
                event.kind = n>j-at ? Finding::Detour : Finding::Reordering;
                event.continuation = route;
                event.main_line = witness;
            }
            add_paths(1);
            event.longest_rejoin = std::max(event.longest_rejoin,n);
            return true;
        }
        if (left<=0) {
            event.kind = Finding::Alternative;
            event.continuation = route;
            event.main_line.clear();
            event.rejoin_to = event.longest_rejoin = 0;
            event.rejoin_paths = 0;
            return false;
        }
        // The other line has just played the original check and a
        // reply. Try pairing a short prefix now. If we cannot prove
        // it, still test the full permutation at each actual join.
        bool new_pair = false;
        if (shared && n<=12) store_exact(pos,turn,left,0);
        bool remember = shared && turn==Attack && n>=4 && n<=12;
        if (remember && paired.empty()) {
            for (const auto& p : prefixes) {
                if (p.matches(pos,n) && permutation(p.witness,route)) {
                    paired = p.witness;
                    new_pair = true;
                    remember = false;
                    break;
                }
            }
        }
        // The check being delayed may itself be played at another
        // distance. Its own placement must be valid on the original
        // line, and the two orders must coincide after this prefix.
        if (paired.empty() && turn==Attack && n>=4 && n<=12 && remaining>=96 &&
            value==score(remaining-1) && placement_choice(line[at],route[n-2],start.king[Defend])) {
            Alignment trial{*this,line.subspan(at),{},{}};
            if (trial.prove(start,route[n-2],true) && n<=int(trial.moves.size()) &&
                same_position(pos,trial.positions[n]) && permutation(std::span(trial.moves).first(n),route)) {
                paired.assign(trial.moves.begin(),trial.moves.begin()+n);
                new_pair = true;
            }
        }
        if (paired.empty() && turn==Attack && n>=4 && n<=12 && remaining>=16 &&
            value==score(remaining-1) &&
            (route[n-2]==line[at] || promotion_choice(route[n-2],line[at]))) {
            std::vector<Move> trial;
            bool found = false;
            // On a long line, proving one tied prefix can avoid
            // enumerating billions of permutations of the suffix.
            try_nodes(shared ? 46'000'000 : remaining>=128 ? 3'000'000 : 30'000,[&] {
                found = tied_order(start,pos,value,line.subspan(at,n),route,trial);
            });
            if (found) {
                paired = std::move(trial);
                new_pair = true;
            }
        }
        if (remember && !paired.empty() && prefixes.size()<512) {
            auto& p = prefixes.emplace_back();
            p.assign(pos,n);
            p.witness = paired;
            p.witness.insert(p.witness.end(),route.begin()+paired.size(),route.end());
        }
        Verified* slot = nullptr;
        // When matching exact scores for a longer line, every possible
        // join is a detour, independent of the order of earlier moves.
        if (!paired.empty() || (same_score && event.length>remaining && remaining>=16)) {
            if (!proved) proved = std::make_unique<Verified[]>(slots);
            auto index = Bounds::index(position_key(pos.key,turn),pos.hand[Attack]);
            slot = &proved[index & (slots-1)];
            if (slot->matches(pos,n)) {
                // The first visit already supplied a witness and the
                // longest distance. Count each route for this prefix.
                add_paths(slot->paths);
                if (new_pair) paired.clear();
                return true;
            }
        }
        const auto prior = event.rejoin_paths;
        auto moves = shared ? shared->get(*this,pos,turn,left) : rejoin_moves(pos,turn,left);
        if (moves.empty()) throw Stop{"inconsistent optimal moves"};
        // Playing the delayed check now can establish a tied prefix
        // after just four plies. Its exact endpoint also helps pair
        // the orders that delay this check by another two plies.
        if (shared && n<=12 && turn==Attack && paired.empty()) {
            auto first = std::find(moves.begin(),moves.end(),line[at]);
            if (first!=moves.end()) std::rotate(moves.begin(),first,first+1);
        }
        for (Move m : moves) {
            pos.play(turn,m);
            route.push_back(m);
            if (!self(self,other(turn),left-2)) return false;
            route.pop_back();
            pos.undo(turn,m);
        }
        if (slot) {
            slot->paths = event.rejoin_paths-prior;
            slot->assign(pos,n);
        }
        if (new_pair) paired.clear();
        return true;
    };
    return visit(visit,Defend,value);
}

// A refutation allowing the attacker to revisit the fixed prefix is also
// valid with the repetition restriction. Reuse these refutations across
// different prefixes and hands. A win still needs a full prefix check.
bool Solver::Impl::escapes(Board b, int plies, int cap) {
    const int prefix = history.end;
    struct Restore {
        Impl& e;
        int prefix;
        ~Restore() {
            e.history.set(prefix);
        }
    } restore{*this,prefix};
    b.key ^= history.salt;
    history.set(-1);
    auto proof = raw_value(b,Defend);
    if (!proof.solved()) {
        Hand h = b.hand[Attack];
        bool wide = plies>0 && count(b.occupied)<24 && number(h,Rook)+number(h,Bishop)>=2;
        const bool short_line = !cap && !wide && plies<32;
        int effort = wide ? WideEscape : escape_effort(plies,h);
        if (cap) effort = std::min(cap,effort);
        // A hand-dominance search can otherwise be abandoned just as
        // it is about to finish, losing its work in the restricted table.
        if (short_line) effort = std::max(effort,24'000'000);
        if (!cap && wide && plies>=18 && prefix==0) {
            // A switch to the restricted table loses hand dominance.
            // With only the initial position banned, let a difficult
            // first check finish the unrestricted test. Any winning
            // line still needs the full prefix-restricted search.
            proof = search_root(b,Defend);
        } else {
            proof = scout(b,Defend,0,effort,Inf);
        }
    }
    if (!proof.solved() && !cap && plies>=16) {
        if (tactical_escape(b)) return true;
        if (plies<96 && count(b.occupied)>=24 && !history.watch &&
            nonpawn_count(b.hand[Attack])<=2 && number(b.hand[Attack],Pawn)>=2 &&
            escape_after_capture(b)) return true;
    }
    return proof.nomate();
}

// Extending a slider's ray may allow a drop on the intended
// square, followed by the original position after a free capture.
// Try the regular replies independently. Only a real reply attaining
// the limit can justify this comparison at the full limit. A failure
// (including a possibly futile reply) just ends the speculative probe.
bool Solver::Impl::placement_window(Board& b, int limit) {
    MoveList replies;
    window_moves(b,Defend,replies);
    if (replies.size<2 || !replies.moves[replies.size-1].is_drop())
        return can(b,Defend,limit,0);
    Move resistance{};
    Bits ignored = 0;
    for (Move m : replies) {
        // A return by a different type on a shared square is still
        // a legal escape. Test the history before skipping the group.
        if (history.banned(position_key(b.key_after(Defend,m),Attack),b.hand[Attack]))
            return false;
        if (m.is_drop() && resistance) {
            if (ignored & bit(m.to())) continue;
            if (neutral(b,m,limit,0,nullptr,true)) {
                ignored |= bit(m.to());
                continue;
            }
        }
        Board after = b;
        after.play(Defend,m);
        if (!can(after,Attack,limit-2,0)) return false;
        if (!resistance && !m.is_drop() && !b.lone_interposition(m) &&
            !can(after,Attack,limit-3,0)) resistance = m;
    }
    if (resistance) store_exact(b,Defend,limit,resistance.code);
    return true;
}

// A more distant check sometimes forces the same slider to stay
// farther away again after the king moves. Try to settle that second
// ray first. It supplies just one candidate for the attacker. The
// outer placement_window still checks the full position and all ties.
bool Solver::Impl::next_placement(Board b, int limit, Move placement,
                                  std::span<const Move> continuation) {
    MoveList legal;
    window_moves(b,Defend,legal);
    Move flight = legal.find(continuation[0].code);
    if (!flight || flight.before!=King) return false;
    b.play(Defend,flight);
    if (history.banned(position_key(b.key,Attack),b.hand[Attack])) return false;
    generate(b,Attack,legal);
    const Move intended = continuation[1];
    for (Move x : legal) {
        if (x.from()!=placement.to() || x.after()!=intended.after() ||
            !(table::between[flight.to()][x.to()] & bit(intended.to()))) continue;
        b.play(Attack,x);
        return !history.banned(position_key(b.key,Defend),b.hand[Attack]) &&
               placement_window(b,limit-4);
    }
    return false;
}

// After a verified drop and recapture, moving the checker farther
// back may still allow that exact recapture. It gives only an upper
// bound for this reply. Test the lower bound, all other replies and
// compatible continuations, including promotions only available from
// the new square. Return no decision if the short probe fails.
std::optional<bool> Solver::Impl::placement_after_drop(Board main, Board other, Move placement,
                                                     std::span<const Move> line, int at, Notice* witness) {
    assert(!history.restricted() && !direct_window && !comparing_blocks);
    MoveList moves;
    window_moves(other,Defend,moves);
    Move drop = moves.find(line[at+1].code);
    if (!drop) return {};
    Board after = other;
    after.play(Defend,drop);
    generate(after,Attack,moves);
    main.play(Attack,line[at]);
    Board reference = main;
    reference.play(Defend,line[at+1]);
    reference.play(Attack,line[at+2]);
    for (Move take : moves) {
        if (take.from()!=placement.to() || take.to()!=drop.to()) continue;
        Board child = after;
        child.play(Attack,take);
        if (!same_position(child,reference)) continue;
        int limit = score(int(line.size())-at-1);
        store_exact(reference,Defend,limit-4,line[at+3].code);
        store_limit(position_key(after.key,Attack),after.hand[Attack],limit-2,
                    Value::win(0,limit-1,take.code),65535);
        struct Reset {
            Impl& e;
            ~Reset() { e.direct_window = e.comparing_blocks = false; }
        } reset{*this};
        direct_window = true;
        std::optional<bool> tied;
        bool finished = try_nodes(1'000'000,[&] {
            if (can(after,Attack,limit-3,0)) return;
            comparing_blocks = true;
            if (!can(other,Defend,limit,0)) return;
            comparing_blocks = false;
            budget.mark("nonlimited",at+1,line[at],placement);
            tied = same_choices(other,main,limit,line[at],witness);
        });
        if (!finished) budget.mark("alternative",at+1,line[at],placement);
        return tied;
    }
    return {};
}

// Test a narrow window before starting an unrestricted length search.
// The caller selects the prefix restriction. In particular it must be
// active when testing a longer line. Hitting this cap proves nothing.
bool Solver::Impl::quick_win(Board b, int limit, int effort, Move placement,
                             std::span<const Move> continuation) {
    auto outer = budget.limits.nodes;
    auto end = budget.stats.nodes+effort;
    const bool local = !outer || end<outer;
    if (!local && history.end<0) return false;
    // A long chase along an open rank can make an inner unrestricted
    // search far more expensive than the entire two-ply extension.
    direct_window = history.end>=0 && limit<=64;
    if (local) budget.limits.nodes = end;
    try {
        bool extended = history.remaining()>=32 && limit==score(history.remaining()+1) &&
                        rules!=Rules::Legal;
        bool wins;
        if (!continuation.empty()) {
            assert(extended && continuation.size()>=2);
            wins = next_placement(b,limit,placement,continuation);
            // Use the prepared interval before starting deep proof
            // searches on each side of the exact score.
            direct_window = true;
            if (wins) wins = placement_window(b,limit);
        } else wins = (placement || extended) ? placement_window(b,limit) : can(b,Defend,limit,0);
        direct_window = false;
        budget.limits.nodes = outer;
        return wins;
    } catch (Stop stop) {
        direct_window = false;
        budget.limits.nodes = outer;
        if (!local || std::string_view(stop.reason)!="nodes") throw;
        path.clear();
        return false;
    }
}

// Searching for a clean line can reject many tied continuations. Only
// the last rejection will be reported. Keep its precise history and
// upper bound so one witness can be recovered after the verdict.
struct Solver::Impl::Alternative {
    Board after;
    int prefix = -1, upper = -1, exact = Infinity;
    bool direct = false;
    std::vector<Move> witness;

    // An escape search may instead have found an unrestricted mate.
    // It proves the dual only if its entire strategy avoids the prefix,
    // including other defences and transpositions with different hands.
    // Keep one example, without copying bounds into the restricted table.
    static Value confirm(Impl& e, Board b, Move check, std::vector<Move>& line) {
        auto& path = e.history;
        const auto unknown = Value::estimate(1,1,0);
        if (path.end<0 || path.end>=MaxPly || path.prior || path.watch || e.joint ||
            !e.retraced.empty() || e.checking_retraces || e.replaying ||
            e.archive.enabled) return unknown;
        struct Restore {
            History& path;
            int at;
            ~Restore() { path.set(at); }
        } restore{path,path.end};
        b.key ^= path.salt;
        path.set(-1);
        auto win = e.raw_value(b,Defend);
        if (!win.mate() || win.len<10 || win.len>=MaxPly-1) return unknown;
        auto prior = std::make_unique<History>(path);
        prior->set(restore.at);
        CheckedProof checked;
        Result sample;
        if (!e.try_nodes(131'072,[&] {
            e.confirm_prefix(b,Defend,win,prior.get(),checked);
            if (checked.graph)
                e.recover(b,Defend,win,sample,ProofLine::Longest,nullptr,nullptr,&checked);
        }) || sample.pv.empty()) return unknown;
        line = std::move(sample.pv);
        line.insert(line.begin(),check);
        return win;
    }

    // Follow one branch of the proof without minimising it.
    // Only use proved checks. Any legal defence is sufficient, so prefer
    // a board move with a known continuation over a string of drops.
    std::vector<Move> example(Impl& e, const Verification& report, bool repair) const {
        const auto& event = report.findings.back();
        std::vector<Move> line{event.move};
        std::vector<StateKey> visited;
        Board b = after;
        Side turn = Defend;
        int left = length(upper);
        for (;;) {
            e.budget.visit(int(line.size()),&b);
            const Key key = position_key(b.key,turn);
            const Hand hand = b.hand[Attack];
            if (e.history.banned(key,hand)) return {};
            for (auto seen : visited)
                if (seen.key==key && seen.hand==hand) return {};
            visited.push_back({key,hand});
            int join = e.history.find(key^e.history.salt,hand,int(report.line.size()));
            if (join>=0) {
                if (join<event.ply) return {};
                line.insert(line.end(),report.line.begin()+join,report.line.end());
                return line;
            }
            MoveList moves;
            b.generate(turn,moves);
            if (turn==Defend && !moves.size) return line;
            if (turn==Defend && repair && !left && e.can(b,Defend,ending(b),0)) return line;
            if (left<=0 || line.size()>=MaxPly-1) return {};
            auto v = e.raw_value(b,turn);
            if (!v.mate() || v.len>left)
                v = e.archive.find(key,hand,left,e.history.restricted());
            Move m{};
            if (v.mate() && v.len<=left) {
                m = moves.find(v.best);
                left = v.len;
            }
            if (turn==Defend) {
                int best = -1;
                for (Move reply : moves) {
                    if (reply.is_drop() && best>=0 && !m.is_drop()) break;
                    b.play(turn,reply);
                    auto child = e.raw_value(b,Attack);
                    b.undo(turn,reply);
                    if (child.mate() && child.len<left && child.len>best) {
                        best = child.len;
                        m = reply;
                    }
                }
                if (!m && repair) m = moves.moves[0];
            } else if (!m) {
                // A displaced check needs an upper bound only. Do not
                // search for a shorter line while restoring the example.
                m = b.mate_one(moves);
                // A winning check may exist only in the bounded table.
                // Its parent's move hint can come from a different window,
                // so test the *child* bound before trusting the move.
                if (!m) for (Move check : moves) {
                    Key child = position_key(b.key_after(Attack,check),Defend);
                    Hand h = b.hand_after(Attack,check);
                    if (!e.history.banned(child,h) &&
                        e.at_limit(child,h,Defend,score(left-1),1,1).mate()) {
                        m = check;
                        break;
                    }
                }
                if (!m && repair) for (Move check : moves) {
                    Board next = b;
                    next.play(Attack,check);
                    if (e.can(next,Defend,score(left-1),0)) {
                        m = check;
                        break;
                    }
                }
            }
            if (!m) return {};
            b.play(turn,m);
            turn = other(turn);
            --left;
            line.push_back(m);
        }
    }

    void explain(Impl& engine, Verification& report, bool brief = false) {
        if (upper < 0) return;
        auto& event = report.findings.back();
        assert(event.kind == Finding::Alternative);
        if (event.length==int(event.continuation.size())) return;
        engine.history.set(prefix);
        struct Restore {
            bool& flag;
            bool previous;
            ~Restore() { flag = previous; }
        } restore{engine.direct_window,engine.direct_window};
        engine.direct_window = direct;
        if (!brief) {
            // A two-ply extension in a historical variation can change
            // the verdict. Only this case needs an optimal witness.
            Board b = after;
            int value = exact == Infinity ? engine.alternative_score(b,upper) : exact;
            Result result;
            engine.exact_line(b,Defend,value,result);
            event.length = 1+length(value);
            event.surplus = value%2!=0;
            event.continuation.resize(1);
            event.continuation.insert(event.continuation.end(),result.pv.begin(),result.pv.end());
            return;
        }
        // Neither a local cutoff nor the recursion guard in this
        // display-only work can invalidate a proved dual. Propagate
        // external stops and failures in the actual verification.
        auto sample = std::move(witness);
        if (sample.empty()) {
            try {
                engine.try_nodes(65'536,[&] {
                    sample = example(engine,report,false);
                    if (sample.empty()) sample = example(engine,report,true);
                });
            } catch (Stop stop) {
                if (std::string_view(stop.reason)!="depth") throw;
                engine.path.clear();
            }
        }
        if (!sample.empty()) {
            event.example = true;
            event.continuation = std::move(sample);
        }
    }
};

// A proved main line already rules out a shorter or equally long
// surplus alternative. Detours in a long chase often cost only two or
// four plies. Try proving the last inequality by a late rejoin first.
int Solver::Impl::alternative_score(Board& b, int upper) {
    int remaining = history.remaining();
    int low = score(remaining-1);
    if (upper>=Infinity) throw Stop{"depth"};
    if (remaining && remaining<32 && count(b.occupied)<24 && upper-low>=16) {
        // On an open board the first proof can be much longer than
        // necessary. Start at the proven lower bound and reuse short
        // refutations. After twelve windows switch to binary search.
        const int end = low+12*4;
        for (int target=low; target<upper && target<end; target+=4) {
            if (can(b,Defend,target,0)) {
                upper = target;
                break;
            }
            low = target+3; // two more plies with surplus
        }
    } else {
        if (remaining<32 || count(b.occupied)<32 || upper<low)
            return optimal(b,Defend,upper);
        if (low==upper || (upper-low<=16 && beyond_line(b,upper-1))) return upper;
        if (!beyond_line(b,low) && can(b,Defend,low,0)) return low;
        low = score(remaining+1,true);
    }
    while (low<upper) {
        int mid = low+(upper-low)/2;
        if (can(b,Defend,mid,0)) upper = mid;
        else low = mid+1;
    }
    return upper;
}

bool Solver::Impl::alternatives(Board& position, std::span<const Move> line, int at,
                                const VerifyOptions& opt, Verification& report, Alternative* pending,
                                TiedMoves* common, Move resume_after) {
    const int remaining = int(line.size()) - at;
    const bool last = remaining == 1;
    const Move chosen = line[at];
    MoveList moves;
    position.generate(Attack,moves);
    if (moves.size == 1) return true;
    // At the first rejected check we must resume in the original order.
    const bool drop_line = opt.all_attacks && !resume_after && !opt.ignore_retraces && rules!=Rules::Legal &&
                           !history.prior && remaining>=32 &&
                           line[at+1].is_drop() && line[at+2].from()==chosen.to() &&
                           line[at+2].to()==line[at+1].to();
    if (drop_line) near_first(moves,chosen,position.king[Defend]);
    const bool symmetric = position.symmetric();
    const int king = position.king[Defend];
    // Certify a promotion or placement choice before considering its
    // reflection. Do not infer equivalence through a chain of notices.
    auto first_notice = report.findings.size();
    if (resume_after)
        while (first_notice && report.findings[first_notice-1].ply==at+1) --first_notice;
    // With a quota, try variations of the proven check before costly
    // unrelated refutations. Keep the order up to the first rejection
    // intact so resuming never omits a check or counts one twice.
    if (symmetric || (opt.all_attacks && opt.dual_limit && !resume_after))
        std::stable_partition(moves.begin(),moves.end(),[&](Move m) {
            return promotion_choice(chosen,m) || placement_choice(chosen,m,king);
        });
    auto paired_check = [&](Move m) {
        if (!symmetric) return false;
        Move paired = m.mirrored();
        if (paired==m) return false;
        if (paired==chosen) return true;
        return std::any_of(report.findings.begin()+first_notice,report.findings.end(),
            [&](const Notice& n) {
                return n.ply==at+1 && n.move==paired &&
                       (n.kind==Finding::PromotionChoice || n.kind==Finding::PlacementChoice);
            });
    };
    const bool reflect = symmetric && !history.prior && retraced.empty() &&
                         fixed_file(line.first(at));
    const bool forced = std::any_of(forced_checks.begin(),forced_checks.end(),
        [&](const ForcedCheck& p) {
            return chosen==p.main && same_position(position,p.parent);
        });
    auto examine = [&](Move m) {
        budget.mark("alternative",at+1,chosen,m);
        if (forced) return true;
        // Reject an immediate return even when the tie test below can
        // otherwise share the unrestricted table.
        if (history.find(position_key(position.key_after(Attack,m),Defend),
                         position.hand_after(Attack,m),at)>=0) return true;
        const bool twin = paired_check(m);
        if (twin && reflect) {
            report.findings.push_back({Finding::SymmetricChoice,at+1,m,remaining,{m},false});
            return true;
        }
        const bool promote = promotion_choice(chosen,m);
        const bool place = placement_choice(chosen,m,position.king[Defend]);
        // find_line has established the exact score of every predecessor.
        // None of them can occur in a proof at or below the intended score.
        // Such a window can reuse the unrestricted minimax table. Restore
        // the prefix as soon as a longer alternative is considered.
        const bool optimal_line = opt.find_line || opt.all_attacks;
        const bool try_tie = optimal_line && remaining>=13 && !promote && !place;
        Board b = position;
        b.play(Attack,m);
        if (std::any_of(open_escapes.begin(),open_escapes.end(),
                        [&](const Board& p) { return same_position(p,b); })) return true;
        if (history.verified && remaining>=96 && m.after()==Horse &&
            distant_escape(b,{position_key(position.key,Attack),position.hand[Attack]})) return true;
        // When there is a long prefix the cheapest escape often forces
        // the attacker back to it. Retain it even for the tie test.
        // A frozen exemption only applies to the unrestricted game.
        // Look there first for interchangeable slider placements.
        const int prefix = at+(history.prior ? history.prior->end+1 : 0);
        const bool crowded = prefix>=16 && count(b.occupied)>=32;
        const bool chase = crowded && remaining>=32 && !(place && opt.all_attacks && !retraced.empty());
        // A different check can force a return to a predecessor in
        // very few plies. Keep the actual prefix. Give more time to
        // checks by the same piece and the opening of the line.
        bool prefix_tie = false;
        if (history.verified && remaining>=96 && !place && count(b.occupied)>=20) {
            history.set(at);
            Board trial = b;
            trial.key ^= history.salt;
            const bool same_piece = !m.is_drop() && m.from()==chosen.from();
            int effort = at<20 ? 6'000'000 : same_piece ? 350'000 : 2'048;
            auto v = scout(trial,Defend,0,effort,Inf);
            bool escaped = v.nomate();
            if (!v.solved() && (raw(m.capture)==Rook || raw(m.capture)==Bishop) &&
                nonpawn_count(b.hand[Attack])>=2) {
                try_nodes(70'000'000,[&] { escaped = recapture_escape(trial,raw(m.capture)); });
            }
            // An optimal-length win in the restricted game is still
            // optimal: the earlier unrestricted pass excluded anything
            // shorter. A longer win does not settle this comparison.
            prefix_tie = !promote && v.mate() && v.len<=remaining-1;
            history.set(-1);
            if (escaped) return true;
        }
        bool prepared = false;
        const bool farther = place && history.verified && rules!=Rules::Legal &&
                             remaining>=32 && remaining<MaxPly-2 &&
                             (table::between[position.king[Defend]][m.to()] & bit(chosen.to()));
        if (farther && line[at+1].before==King && line[at+2].from()==chosen.to()) {
            history.set(at);
            Board trial = b;
            trial.key ^= history.salt;
            prepared = quick_win(trial,score(remaining+1),1'000'000,m,line.subspan(at+1));
        }
        bool repaired = false;
        if (!prefix_tie && !place && remaining>=128 && history.verified &&
            m.is_drop() && m.before==Bishop) {
            history.set(-1);
            Alignment trial{*this,line.subspan(at),{},{}};
            std::vector<Move> earlier;
            repaired = trial.diagonal_first(position,m,opt.thematic ? &earlier : nullptr);
            if (repaired && opt.thematic) {
                guard_orders(position,line.subspan(at),m);
                // The lower bounds for other orders can displace the
                // answers at the original fork. Restore the proven
                // strict upper bounds for these exact child positions.
                const int high = score(remaining-2)-1;
                for (Move d : earlier) {
                    auto key = position_key(b.key_after(Defend,d),Attack);
                    store_limit(key,b.hand[Attack],high,Value::win(0,high+1),65535);
                }
            }
        }
        // A distant placement can be optimal even when a raw proof
        // includes extra pairs of interpositions. Check the proposed
        // common path in the actual restricted game first.
        bool aligned = false;
        if (!prefix_tie && !repaired && !prepared && remaining>=96 && history.verified && !promote &&
            (place || m==line[at+2])) {
            Alignment trial{*this,line.subspan(at),{},{}};
            history.set(-1);
            if (farther && trial.distant_diagonal(position,m)) aligned = true;
            else {
                trial.moves.clear();
                trial.positions.clear();
                history.set(at);
                Board start = position;
                start.key ^= history.salt;
                aligned = trial.prove(start,m,place);
            }
            if (aligned && !twin && (place || !opt.thematic)) {
                // In standard mode the exchange itself is a dual.
                // The proved prefix plus the original tail supplies
                // its exact continuation without another minimisation.
                auto kind = place ? Finding::PlacementChoice : Finding::Alternative;
                Notice event{kind,at+1,m,remaining,{m}};
                if (opt.explain) {
                    auto split = line.begin()+at+trial.moves.size();
                    if (place) event.main_line.assign(line.begin()+at,split);
                    else trial.moves.insert(trial.moves.end(),split,line.end());
                    event.continuation = std::move(trial.moves);
                }
                report.findings.push_back(std::move(event));
                if (!place && pending) *pending = {};
                return place || opt.all_attacks;
            }
        }
        const bool shared = repaired || (!prefix_tie && optimal_line && !chase && !prepared && !aligned &&
                            (last || promote || place || try_tie));
        history.set(shared ? -1 : at);
        b.key ^= history.salt;
        std::optional<bool> interchangeable;
        Notice event{Finding::Alternative,at+1,m,-1,{m}};
        auto* witness = opt.explain ? &event : nullptr;
        if (drop_line && shared && place &&
            (table::between[position.king[Defend]][m.to()] & bit(chosen.to())))
            interchangeable = placement_after_drop(position,b,m,line,at,witness);
        // The same comparison is useful at the original length, even
        // in a shared window with no longer detour to classify. A
        // successful test still needs the continuation comparison below.
        bool fits = prefix_tie || repaired || aligned || interchangeable.has_value() ||
                    (!prepared && place && (history.verified || (shared && opt.all_attacks)) &&
                     remaining>=32 && rules!=Rules::Legal && quick_win(b,score(remaining-1),150'000,m));
        // The only escape may lead back into the prefix. On crowded
        // boards look for it even near the end of the line, before
        // starting an unrestricted search. A restricted win does not
        // certify a tie or any of the frozen exemptions.
        if (!fits && shared && !retraced.empty() && at>=16 &&
            ((place && remaining>=32) || (try_tie && crowded))) {
            history.set(at);
            Board fixed = b;
            fixed.key ^= history.salt;
            Value test = raw_value(fixed,Defend);
            if (!test.solved())
                test = crowded ? scout(fixed,Defend,0,8'000'000,Inf)
                               : scout(fixed,Defend,0,300'000,Inf);
            history.set(-1);
            if (test.nomate()) return true;
        }
        // The king may take a different flight and return after an
        // extra pair of plies. Test this window under the full prefix
        // before an expensive escape scout. We still check for a tie.
        if (!fits && !prepared && chase && farther)
            prepared = quick_win(b,score(remaining+1),1'000'000,m);
        Value proof = Value::estimate(1,1,0);
        std::vector<Move> example;
        if (!fits && !prepared && chase && (promote || place)) {
            proof = raw_value(b,Defend);
            if (!proof.solved()) proof = scout(b,Defend,0,LongEscape,Inf);
            if (proof.nomate()) return true;
        }
        // On an open board a failed shorter-mate test often already
        // suggests the only escape. Give easy ties priority. If the
        // tie test stalls, try that legal reply without a ply limit
        // before spending more on the score. Only an actual disproof
        // refutes the check, even if the suggested move is a block.
        bool compare = promote || place;
        // A previous lower-bound search may have proved this very check,
        // including a few extra interpositions. Shorten that proof from
        // its leaves before opening another window at the point of the
        // fork. A tie still needs the normal continuation comparison.
        if (compare && !fits && !prepared && shared && remaining>=25 && remaining<96 &&
            !history.restricted() && !history.watch && !joint && retraced.empty() &&
            !checking_retraces) {
            auto known = raw_value(b,Defend);
            if (known.mate() && known.len>=remaining && known.len<=remaining+16) {
                const int tie = score(remaining-1);
                try_nodes(2*CheckScout,[&] {
                    fits = refine_proof(b,Defend,known,tie)<=tie;
                });
            }
        }
        if (!at && shared && !fits && !prepared && compare && remaining>=17 &&
            !history.restricted() && !history.watch && !joint && retraced.empty() &&
            !checking_retraces && count(b.occupied)<14 && nonpawn_count(b.hand[Attack])>=4) {
            const auto key = position_key(b.key,Defend);
            const auto h = b.hand[Attack];
            const int tie = score(remaining-1);
            auto reply = at_limit(key,h,Defend,tie-1,1,1).best;
            compare = !try_nodes(200'000,[&] {
                Board copy = b;
                fits = can(copy,Defend,tie,0);
            });
            if (compare) {
                if (!reply) reply = at_limit(key,h,Defend,tie,1,1).best;
                MoveList replies;
                b.generate(Defend,replies);
                if (Move d = replies.find(reply)) {
                    Board child = b;
                    child.play(Defend,d);
                    if (scout(child,Attack,0,LongEscape,Inf).nomate()) return true;
                }
            }
        }
        int upper;
        if (last) {
            // On the final attack only an alternative immediate mate
            // leaving material is a dual. Longer lines need no search.
            upper = ending(b);
            if (!can(b,Defend,upper,0)) return true;
        } else if (fits || (compare && can(b,Defend,score(remaining-1),0)) ||
                   (try_tie && quick_win(b,score(remaining-1),4096))) {
            // Classify interchangeable checks before spending
            // time proving every possible chain of interpositions.
            upper = score(remaining-1);
        } else {
            if (shared) {
                history.set(at);
                b.key ^= history.salt;
            }
            // A different placement of a slider can cost a single
            // extra pair of moves. Try that window before DFPN follows
            // an arbitrarily long chase. A miss still needs full search.
            if (prepared || (place && remaining<MaxPly-2 &&
                quick_win(b,score(remaining+1),remaining<=31 ? 35'000'000 : 4'000'000))) {
                upper = score(remaining+1);
            } else {
                if (!proof.solved() && !m.is_drop() && m.from()==chosen.from() &&
                    remaining>=16 && history.end==at && !joint && !history.watch) {
                    // Moving the same piece to the king's next square
                    // can make the entire suffix legal with a different
                    // reserve. Rebuild every move and solve the actual
                    // position, including all other defences.
                    if (remaining>=26 && remaining<=144 && !promote && !place &&
                        line[at+1].before==King && line[at+1].to()==m.to() &&
                        replayable(b,Defend,line.subspan(at+1))) {
                        try_nodes(12'000'000,[&] {
                            seed_line(b,Defend,line.subspan(at+1));
                            proof = search_root(b,Defend);
                        });
                    }
                    if (!proof.solved() && count(b.occupied)>=24 && refute_after_flight(b))
                        return true;
                }
                if (!proof.solved() && m.is_drop() && m.before==Pawn && remaining>=26 &&
                    number(b.hand[Attack],Pawn)==1 && !nonpawn_count(b.hand[Attack]) &&
                    count(b.occupied)>=28 && !joint && !history.watch &&
                    pawn_escape(b,true)) return true;
                if (chase && !proof.solved()) {
                    proof = raw_value(b,Defend);
                    if (!proof.solved() && escapes(b,0,200'000)) return true;
                    if (!proof.solved()) proof = scout(b,Defend,0,LongEscape,Inf);
                }
                if (!proof.solved() && escapes(b,remaining-1)) return true;
                if (!proof.solved() && !opt.thematic && !twin && remaining>=5)
                    proof = Alternative::confirm(*this,b,m,example);
                if (!proof.solved()) {
                    // A single predicted checking sequence can exhaust
                    // the stack. Retry from the same position and prefix
                    // with competing replies and no pattern prediction.
                    // A depth cutoff is never evidence of an escape.
                    Board trial = b; // an interrupted search skips undo()
                    try {
                        proof = search_root(trial,Defend);
                    } catch (Stop stop) {
                        if (std::string_view(stop.reason)!="depth") throw;
                        path.clear();
                        proof = scout(b,Defend,0,WideEscape,Inf);
                        if (!proof.solved()) throw;
                    }
                }
                if (proof.nomate()) return true;
                upper = score(proof.len);
            }
        }
        // A non-symmetric history may refute one wing, or change its
        // length. Only classify the twin once it really mates.
        if (twin) {
            event.kind = Finding::SymmetricChoice;
            report.findings.push_back(std::move(event));
            return true;
        }
        // The first test of a promotion/placement used the intended
        // length. If that window failed, no longer branch can be tied.
        // Repeating the failed test with a restricted prefix is costly.
        if ((promote || place) && upper<=score(remaining-1)) {
            if (!interchangeable.has_value()) {
                budget.mark("nonlimited",at+1,chosen,m);
                Board other = position;
                other.key ^= history.salt;
                other.play(Attack,chosen);
                // In the unrestricted game the precheck already excluded
                // a shorter or surplus solution through either move.
                interchangeable = (optimal_line && history.end<0)
                    ? same_choices(b,other,score(remaining-1),chosen,witness)
                    : equivalent(b,other,score(remaining-1),chosen,witness);
            }
            if (*interchangeable) {
                // A farther placement can return here by taking a
                // block for free. Matching continuations may have evicted
                // the bound, so retain this proven sibling as well.
                if (place && opt.all_attacks && !history.restricted())
                    store_exact(b,Defend,score(remaining-1),0);
                event.kind = promote ? Finding::PromotionChoice : Finding::PlacementChoice;
                event.length = remaining;
                event.surplus = false;
                report.findings.push_back(std::move(event));
                return true;
            }
        }
        int exact = prefix_tie || repaired ? upper : Infinity;
        if (exact!=Infinity) {
            event.length = remaining;
            event.surplus = false;
        }
        if (last) {
            event.length = 1;
            event.surplus = b.hand[Attack]!=0;
            if (!b.hand[Attack]) event.kind = Finding::LastMove;
        } else if (opt.thematic) {
            budget.mark("alternative_length",at+1,chosen,m);
            if (!retraced.empty() && history.end==at &&
                upper>score(remaining-1) && check_detour(position,line,at,event)) {
                // A separately proved detour already has a more specific
                // witness. A failure to rejoin does not disqualify a
                // longer nonpromotion with this independent score.
                if (event.kind==Finding::Alternative && longer_twin(chosen,remaining,event))
                    event.kind = Finding::LongerNonpromotion;
                report.findings.push_back(std::move(event));
                if (!opt.all_attacks && report.findings.back().kind==Finding::Alternative)
                    return false;
                return true;
            }
            if (exact==Infinity) exact = alternative_score(b,upper);
            event.length = 1+length(exact);
            event.surplus = exact%2!=0;
            if (longer_twin(chosen,remaining,event)) {
                longer_nonpromotion(b,exact,event,opt.explain);
            } else if (exact==score(remaining-1) && !promote && !place) {
                budget.mark("nonlimited",at+1,chosen,m);
                Board other = position;
                other.key ^= history.salt;
                other.play(Attack,chosen);
                thematic_choice(b,other,chosen,exact,optimal_line && history.end<0,event);
            }
            if (event.kind==Finding::Alternative && exact>=score(remaining-1)) {
                budget.mark("rejoin",at+1,chosen,m);
                rejoins(b,line,at,exact,event,false,repaired ? common : nullptr);
            }
        }
        bool ok = event.kind != Finding::Alternative;
        if (!ok && pending && !last) {
            bool narrow = place && remaining<=31 && upper==score(remaining+1);
            *pending = {b,history.end,upper,exact,narrow,std::move(example)};
        }
        report.findings.push_back(std::move(event));
        if (!ok) {
            if (!opt.all_attacks) return false;
            if (pending && !last) {
                budget.mark("counterexample",at+1,chosen,m);
                pending->explain(*this,report,opt.brief);
            }
        }
        return true;
    };
    // An escape also refutes its mirror when the forbidden prefix is
    // symmetric. A mating check still needs its own classification.
    MoveList refuted;
    for (Move m : moves) {
        if (m==chosen) continue;
        if (resume_after) {
            if (m==resume_after) resume_after = {};
            continue;
        }
        if (reflect && refuted.find(m.mirrored().code)) continue;
        const auto before = report.findings.size();
        if (!examine(m)) return false;
        if (reflect && report.findings.size()==before) refuted.add(m);
        if (opt.all_attacks && report.findings.size()>before &&
            report.findings.back().kind==Finding::Alternative &&
            ++report.duals==opt.dual_limit) return false;
    }
    if (resume_after) throw Stop{"missing first alternative"};
    history.set(-1);
    return true;
}

// The checker may be sacrificed on another square, or be left behind
// for the rest of the line. The same defence and checks can then be
// legal for dozens of plies without ever reaching the same board.
// Try to establish one resisting reply from the end of this new line.
// The exact search at the parent is still responsible for all checks.
bool Solver::Impl::check_siblings(const Board& b, std::span<const Move> line) {
    assert(!replaying && !joint && history.end<0 && defence_at<0 && line.size()>=3);
    const Move main = line.front();
    const int target = score(int(line.size())-1);
    bool proved = false;
    MoveList checks, legal;
    b.generate(Attack,checks);
    for (Move m : checks) {
        if (m.from()!=main.from() || m.to()==main.to()) continue;
        Board q = b;
        q.play(Attack,m);
        const Key key = position_key(q.key,Defend);
        const Hand hand = q.hand[Attack];
        if (history.banned(key,hand) || at_limit(key,hand,Defend,target-1,1,1).solved()) continue;
        q.generate(Defend,legal);
        Move reply = legal.find(line[1].code);
        // A potentially futile block cannot supply the lower bound.
        if (!reply || reply.is_drop() || q.lone_interposition(reply)) continue;
        Board after = q;
        after.play(Defend,reply);
        auto tail = line.subspan(2);
        // Fail cheaply if the change affects even the physical moves.
        // A legal replay by itself gives no information about the score.
        auto follows = [&](Board pos) {
            Side turn = Attack;
            for (Move old : tail) {
                pos.generate(turn,legal);
                Move actual = legal.find(old.code);
                if (!actual) return false;
                pos.play(turn,actual);
                turn = other(turn);
            }
            return !pos.hand[Attack];
        };
        if (!follows(after)) continue;
        if (try_nodes(500'000,[&] { can(q,Defend,target-1,0); })) continue;
        Verification trial;
        VerifyOptions check;
        check.optimal_only = true;
        check.explain = false;
        bool exact = false;
        // A local stop leaves only independent bounds in the tables.
        try_nodes(180'000'000,[&] {
            SideLine scope(*this);
            exact = verify_line(after,tail,check,trial);
        });
        if (!exact || trial.surplus) continue;
        // The reply attains target. There may be a better defence.
        auto lower = Value::lose(0);
        lower.len = std::uint16_t(target+1);
        lower.best = reply.code;
        store_limit(key,hand,target-1,lower,65535);
        proved = true;
    }
    return proved;
}

bool Solver::Impl::verify_line(Board b, std::span<const Move> source, const VerifyOptions& opt,
                               Verification& report, Alternative* pending, int trial_before,
                               bool fixed_first, int checked_prefix) {
    const Board initial = b;
    TiedMoves common;
    if (pending) pending->upper = -1;
    auto fail = [&](Finding kind, int ply, Move m = Move{}) {
        report.findings.push_back({kind,ply,m,-1,{}});
        return false;
    };
    int size = int(source.size());
    bool trace = budget.observer && !replaying && !fixed_first;
    if (trace) budget.mark("legality");
    Side turn = Attack;
    for (int i = 0; i <= size; ++i) {
        Key k = position_key(b.key,turn);
        if ((i>=int(fixed_first) && history.earlier(k,b.hand[Attack])>=0) ||
            history.find(k,b.hand[Attack],i-1)>=0)
            return fail(Finding::Repetition,i,i ? source[i-1] : Move{});
        history.add(i,k,b.hand[Attack]);
        if (i == size) break;
        auto& moves = frame(0).moves();
        b.generate(turn,moves);
        Move m = moves.find(source[i].code);
        if (!m) return fail(Finding::Illegal,i+1,source[i]);
        report.line.push_back(m);
        b.play(turn,m);
        turn = other(turn);
    }
    if (turn != Defend) return fail(Finding::NotTerminal,size);
    if (trace) budget.mark("terminal",size,source.back());
    if (opt.ignore_retraces && retraced.empty()) {
        prepare_retraces(initial,report.line);
        prepare_pawn_returns(initial,report.line,report);
    }
    if (!can(b,turn,ending(b),0)) return fail(Finding::NotTerminal,size);
    report.surplus = b.hand[Attack] != 0;
    if (report.surplus && !opt.optimal_only) return fail(Finding::Surplus,size);
    // Enumeration keeps the verified line. Searching for a clean line
    // may select a tied move followed by an optimal continuation.
    bool verified = (opt.all_attacks || opt.find_line) && !opt.ignore_retraces;
    // Only the unrestricted pass can rely on the frozen exemptions.
    // A prefix-restricted alternative may no longer be able to return.
    if (verified && retraced.empty()) history.verified = size;

    // Keep the move proving the inequality when this call found one.
    // With only a cached bound, recover a witness by testing legal moves.
    auto conflict = [&](Finding kind, int at, int value, std::uint16_t witness) {
        if (trace) budget.mark("counterexample",at+1,report.line[at]);
        Notice event{kind,at+1,{},-1,{}};
        try {
            int threshold = value + (turn==Defend ? 1 : -1);
            if (witness) {
                auto& moves = frame(0).moves();
                window_moves(b,turn,moves);
                event.move = moves.find(witness);
            }
            if (!event.move) event.move = principal(b,turn,threshold,0);
            event.continuation.push_back(event.move);
            if (opt.explain && (kind!=Finding::LongerDefense ||
                                (!opt.ignore_retraces && !explain_laps(b,report.line,event)))) {
                Board child = b;
                child.play(turn,event.move);
                int upper = threshold-2;
                if (turn==Defend) {
                    // The witness may lengthen the mate or escape it.
                    auto proof = search_root(child,Attack);
                    if (proof.nomate()) event.kind = Finding::Escape;
                    else upper = score(proof.len);
                }
                if (event.kind!=Finding::Escape) {
                    auto side = other(turn);
                    int exact = optimal(child,side,upper);
                    event.length = 1+length(exact);
                    event.surplus = exact%2!=0;
                    Result reply;
                    exact_line(child,side,exact,reply);
                    event.continuation.insert(event.continuation.end(),reply.pv.begin(),reply.pv.end());
                }
            }
        } catch (Stop stopped) {
            if (opt.ignore_retraces && kind==Finding::LongerDefense &&
                (!event.move || event.move.is_drop())) throw;
            report.reason = std::string("counterexample: ")+stopped.reason;
            path.clear();
        }
        report.findings.push_back(std::move(event));
        return false;
    };

    // Joint proofs can only establish the lower inequality. Continue to
    // verify every recorded defence and each upper bound in the real game.
    // An immutable prefix is common to the whole interval. A moving
    // ban on earlier plies of this line would change between claims.
    bool eligible = opt.optimal_only && rules!=Rules::Legal && history.end<0;
    int established = size, auxiliary_suffix = size;
    struct Reset {
        Impl& e;
        ~Reset() { e.long_line = false; }
    } reset{*this};
    // Induct from the terminal position. At a defense all replies have to
    // be no longer than the established suffix. At an attack even a longer
    // winning alternative matters, unless explicitly bounded by the caller.
    // The alternative check itself is prescribed. Its parent belongs
    // to the forbidden prefix and must never receive a suffix score.
    for (int i = size-1; i >= std::max(int(fixed_first),checked_prefix); --i) {
        Move m = report.line[i];
        turn = other(turn);
        b.undo(turn,m);
        if (trace) budget.mark(turn==Defend ? "defense" : opt.optimal_only ?
                               "optimality" : "checks",i+1,m);
        const int value = score(size-i,report.surplus);
        std::uint16_t witness;
        long_line = eligible && budget.stats.nodes>=opt.joint_after;
        // On medium lines, try individual answers to an expensive
        // question. A fixed prefix or a replay changes the history
        // available to an individual search. Keep such windows whole.
        bool separate = eligible && size<=64 && !joint && !history.restricted() &&
                        !history.watch && !replaying && !opt.ignore_retraces &&
                        value>=score(20) && value<=score(50);
        if (turn==Attack && i<established && !replaying && !opt.ignore_retraces && !history.prior &&
            m.promotes() && (long_line || !opt.optimal_only))
            try_promotion(b,std::span(report.line).subspan(i));
        if (turn == Defend) {
            // A proved line and the tied variations chosen by find_line
            // already include every effective defence at its exact score.
            if (!verified) {
                if (!retraced.empty()) retraced_squares(b);
                std::span<const Loop> known;
                if (opt.ignore_retraces && i+1<trial_before) known = report.retrace_loops;
                bool fits;
                if (separate && value>=score(31)) {
                    long_line = false;
                    fits = split_defence(b,value,&witness);
                } else fits = check_defences(b,i,m,value,nullptr,report.line,&witness,known);
                if (!fits)
                    return conflict(Finding::LongerDefense,i,value,witness);
                if (futile(b,m,value))
                    return fail(m.is_drop() ? Finding::FutileDrop : Finding::FutileBoardBlock,i+1,m);
            }
        } else if (opt.optimal_only) {
            // The supplied move attains value by induction. Only a
            // strictly better score contradicts optimality, even on a tie
            // in the number of plies.
            // A bound on a sibling in the real game need not apply in
            // the relaxed joint game. Try it in the real comparison.
            const bool prepared = long_line && i<established && !replaying && !report.surplus &&
                                  !history.watch && !opt.ignore_retraces && retraced.empty() &&
                                  size-i>=32 && size-i<=96 &&
                                  check_siblings(b,std::span(report.line).subspan(i));
            bool resisted = false;
            if (eligible && i<established && !replaying && !history.watch &&
                !opt.ignore_retraces && retraced.empty() && !joint) {
                if (long_line && size-i>=5 && !history.prior &&
                    force_check(b,std::span(report.line).subspan(i),i,value)) {
                    // force_check proves the lower bound in the same
                    // relaxed game as the joint interval.
                    established = i;
                    resisted = true;
                } else if (long_line && size>=96 && size-i>=48)
                    resisted = resist_siblings(b,report.line,i,value-1);
                else if (size-i>=17 && size-i<=83 && count(b.occupied)<24)
                    resisted = open_siblings(b,m,value-1);
            }
            if (!resisted && separate && i<established) {
                bool grouped = false;
                if (long_line && i>=2) {
                    int first = i+1;
                    bool confirmed = false;
                    grouped = try_nodes(1'000'000,[&] {
                        confirmed = confirm_attack(b,i,report.line,value,first,false,&witness);
                    });
                    if (grouped) {
                        established = first;
                        if (!confirmed) return conflict(Finding::BetterAttack,i,value,witness);
                    }
                }
                long_line = false;
                if (!grouped && split_attack(b,value-1,std::span(report.line).subspan(i),&witness))
                    return conflict(Finding::BetterAttack,i,value,witness);
            } else if (!resisted && !prepared && long_line && i>=2 && i<established) {
                bool gap = !replaying && i+1<auxiliary_suffix && value>=score(96);
                bool confirmed = confirm_attack(b,i,report.line,value,established,gap,&witness);
                if (!confirmed) return conflict(Finding::BetterAttack,i,value,witness);
            } else if (!resisted && i<established && can(b,turn,value-1,0,&witness))
                return conflict(Finding::BetterAttack,i,value,witness);
        } else if (!alternatives(b,report.line,i,opt,report,pending,&common)) {
            return false;
        }
        // The verified suffix gives an upper bound even if alternative
        // checks were tested under a history restriction. In check mode
        // both inequalities were proved without any such restriction.
        const Key k = position_key(b.key,turn);
        const Hand h = b.hand[Attack];
        if (opt.optimal_only || verified) {
            store_exact(b,turn,value,m.code);
            if (i>=established || (long_line && turn==Defend && i+1==auxiliary_suffix &&
                                   !m.is_drop() && !b.lone_interposition(m))) {
                // A regular defence also inherits its child's proved
                // lower bound. The real upper bound applies to both games.
                auto low = Value::lose(0);
                low.len = std::uint16_t(value+1);
                low.best = m.code;
                store_limit(k,h|LineProof::Tag,value-1,low,65535);
                auxiliary_suffix = i;
            }
        } else {
            auto high = Value::win(0,value+1,m.code);
            store_limit(k,h,value,high,65535);
        }
        ++report.checked;
    }
    return true;
}

// A defence is tied if the attacker cannot improve on the known score.
// Near the end of a very long proof the two scores may differ only in
// surplus. Working backwards from the verified suffix can be much cheaper
// than trying to disprove the tighter bound from the branch point.
bool Solver::Impl::resists(Board& b, Move defence, int limit) {
    if (limit>=96 && !defence.is_drop()) {
        auto v = at_limit(b.key,b.hand[Attack],Attack,limit,1,1);
        if (v.solved()) return v.nomate();
        // A long physical proof left in the table can hide a short
        // win after a different flight. One win strictly below the
        // tied score suffices, even with pieces left in hand.
        if (!direct_window) {
            struct Restore {
                bool& direct;
                ~Restore() { direct = false; }
            } restore{direct_window};
            direct_window = true;
            Board trial = b;
            bool short_win = false;
            if (try_nodes(8192,[&] { short_win = can(trial,Attack,score(17),0); }) &&
                short_win) return false;
        }
        auto proof = raw_value(b,Attack);
        if (!proof.solved()) proof = scout(b,Attack,0,8000000,Inf);
        if (proof.nomate()) return true;
        if (proof.mate()) {
            if (score(proof.len,proof.hand!=b.hand[Attack])<=limit) return false;
            // Repeated interpositions can make a legal proof look much
            // longer than a tied reply. Try to reuse the proof when it
            // is long enough for refine_path to group the comparisons.
            // A failed trial leaves the actual window to can() below.
            if (proof.len>=96 && proof.len<=2*length(limit) && rules!=Rules::Legal &&
                !history.restricted() && !history.watch && !joint && !checking_retraces &&
                retraced.empty() && defence_at<0 && !wide_window && !direct_window && !replaying) {
                SideLine trial(*this);
                bool survives;
                if (try_nodes(8'000'000,[&] {
                    survives = refine_proof(b,Attack,proof,limit,RefinementLevels)>limit;
                })) return survives;
            }
            if (score(proof.len)<=limit+24)
                return refine_proof(b,Attack,proof)>limit;
        }
    }
    return !can(b,Attack,limit,0);
}

// A tied defence can lead to a dual even if another defence of equal
// length and material leads to a clean problem (希望限定). Enumerate tied
// moves lazily. A dual on ply i rules out every suffix with that prefix,
// except when the thematic rejoining test depends on the future line.
bool Solver::Impl::find_line(Board pos, std::vector<Move> line, const VerifyOptions& opt,
                             Verification& report, Alternative* pending, int fixed, int checked_prefix) {
    assert(0<=checked_prefix && checked_prefix<=fixed);
    struct Branch {
        bool generated = false;
        std::vector<Move> moves;
        Bits tried = 0, ignored = 0;
    };
    const int n = int(line.size());
    std::vector<Branch> branches(n);
    // A dual near the root may already make later choices immaterial.
    // On an exact line a tied check cannot require revisiting a prefix
    // whose exact value is strictly larger. Use cached proofs first,
    // then try a different capture on the same square very briefly.
    // A failed probe leaves the ordinary enumeration unchanged.
    int allowance = 65'536;
    const auto first_trial = budget.stats.nodes;
    int endings = 4;
    auto earlier_dual = [&](const Board& b, int i) {
        MoveList checks;
        window_moves(b,Attack,checks);
        const int target = score(n-i-1);
        for (Move m : checks) {
            if (!separate_sources(m,line[i])) continue;
            auto key = position_key(b.key_after(Attack,m),Defend);
            auto known = at_limit(key,b.hand_after(Attack,m),Defend,target,1,1);
            if (known.mate()) return true;
            if (known.nomate() || !allowance || m.to()!=line[i].to()) continue;
            Board next = b;
            next.play(Attack,m);
            bool tied = false;
            auto start = budget.stats.nodes;
            try_nodes(std::min(allowance,8'000),[&] { tied = can(next,Defend,target,0); });
            allowance -= int(std::min<std::uint64_t>(allowance,budget.stats.nodes-start));
            if (tied) return true;
        }
        return false;
    };
    for (;;) {
        history.reset(next_line++);
        report.line.clear();
        report.findings.clear();
        report.checked = 0;
        report.reason.clear();
        if (verify_line(pos,line,opt,report,pending,0,false,checked_prefix)) return true;
        if (report.findings.empty() || report.findings.back().kind!=Finding::Alternative)
            return false;
        int at = opt.thematic ? n-1 : report.findings.back().ply-1;
        // A choice can connect the same source or its reflection.
        // Other pairs of winning sources cannot be repaired here.
        if (!opt.thematic && at+1<n && separate_sources(report.findings.back().move,line[at])) {
            if (!at) return false;
            --at;
        }
        history.set(-1);
        const bool verified = history.verified==n && !history.restricted() &&
                              !history.watch && !joint && !checking_retraces;
        // If even the last three plies have a dual, try a few cheap
        // tied endings before jumping back to an earlier dual. The last
        // failed line will also be used to list all the other solutions.
        // The shortcut only changes the order of that work.
        const bool try_ending = report.findings.back().ply+2>=n && endings>0 &&
                                budget.stats.nodes-first_trial<65'536;
        if (try_ending) --endings;
        Board b = pos;
        for (int j=0; j<at; ++j) {
            if (verified && !opt.thematic && !try_ending && j>=fixed && !(j&1) && j+2<at &&
                earlier_dual(b,j)) {
                // A different *earlier* defence could still avoid
                // both winning checks. Keep the original witness for
                // reporting if none of these earlier choices works.
                if (j==fixed) return false;
                at = j-1;
                b.undo(Defend,line[at]);
                break;
            }
            b.play(Side(j&1),line[j]);
        }
        bool changed = false;
        for (; at>=fixed; --at) {
            budget.visit(0,&b);
            Side side = Side(at&1);
            int value = score(n-at);
            auto& branch = branches[at];
            if (!branch.generated) {
                MoveList list;
                window_moves(b,side,list);
                // Mirrored subtrees give identical answers to "is there
                // a clean line?" Keep the full list for reporting ties.
                const bool reflect = !history.prior && retraced.empty() &&
                                     b.symmetric() && fixed_file(std::span(line).first(at));
                if (reflect) list.fold_mirrors();
                for (Move m : list)
                    if (m!=line[at] && (!reflect || m!=line[at].mirrored())) branch.moves.push_back(m);
                std::reverse(branch.moves.begin(),branch.moves.end());
                branch.generated = true;
            }
            while (!branch.moves.empty()) {
                Move m = branch.moves.back();
                branch.moves.pop_back();
                const bool drop = side==Defend && m.is_drop();
                if (drop && (branch.ignored & bit(m.to()))) continue;
                budget.mark("tie",at+1,line[at],m);
                // The confirmed reply already attains value. If it
                // precedes this square in the order used by prior_within,
                // one virtual take proves *all* drops here futile.
                // Neither a block on the same square nor a farther
                // block may be used to justify this shortcut.
                if (drop && verified && rules!=Rules::Legal && !(branch.tried & bit(m.to())) &&
                    (line[at].is_drop() ?
                        distance(line[at].to(),b.king[Defend])<distance(m.to(),b.king[Defend]) :
                        !b.lone_interposition(line[at]))) {
                    if (at_limit(b.key_after(Defend,m),b.hand_after(Defend,m),Attack,value-3,1,1).mate())
                        continue;
                    branch.tried |= bit(m.to());
                    Board trial = b;
                    bool omit = false;
                    if (try_nodes(150'000,[&] { omit = neutral(trial,m,value,0); }) && omit) {
                        branch.ignored |= bit(m.to());
                        continue;
                    }
                }
                b.play(side,m);
                bool tied = side==Attack ? can(b,Defend,value-2,0)
                                         : resists(b,m,value-3);
                b.undo(side,m);
                if (!tied) continue;
                bool whole_square = false;
                if (side==Defend && futile(b,m,value,whole_square)) {
                    if (whole_square) branch.ignored |= bit(m.to());
                    continue;
                }
                // We now have two optimal checks from distinct sources.
                // At least one will be a dual for *any* choice of attack
                // here. Neither its replies nor another tied check can
                // repair this prefix. Keep the previous witness intact.
                if (side==Attack && !opt.thematic && at+1<n && separate_sources(m,line[at])) {
                    branch.moves.clear();
                    break;
                }
                line[at] = m;
                b.play(side,m);
                for (int j=at+1; j<n; ++j) {
                    branches[j] = {};
                    line[j] = principal(b,Side(j&1),score(n-j),0);
                    b.play(Side(j&1),line[j]);
                }
                changed = true;
                break;
            }
            if (changed) break;
            if (at) b.undo(other(side),line[at-1]);
        }
        if (!changed) return false;
    }
}

// Enumerate tied defences on the final line only. With completeness
// enabled, also test which of them make a dual unavoidable (希望限定).
void Solver::Impl::assess(const Board& pos, Side first, const Options& options, Analysis& answer) {
    if (!answer.exact) throw Stop{"unproved principal variation"};
    answer.partial_duals = false;
    answer.ties_checked = false;
    auto& report = answer.check;
    auto& main = answer.line.pv;
    const int total = int(main.size());
    auto each_tie = [&](Board b, Side turn, int begin, auto visit) {
        history.reset();
        // Listing the ties can start long after minimisation. Restore
        // exact suffix scores for variations rejoining this very line.
        // A changed prefix or historical exception needs its own search.
        if (total-begin>=32 && !options.historical && !history.restricted() &&
            !joint && retraced.empty()) {
            Board q = b;
            Side side = turn;
            for (int i=begin; i<total; ++i) {
                store_exact(q,side,score(total-i,answer.line.surplus),main[i].code);
                q.play(side,main[i]);
                side = other(side);
            }
        }
        for (int i=begin; i<total; ++i,turn=other(turn)) {
            Move chosen = main[i];
            if (turn==Defend) {
                budget.mark("tie",i+1,chosen);
                const int value = score(total-i,answer.line.surplus);
                for (Move m : optimal_moves(b,Defend,value,chosen)) {
                    if (m==chosen) continue;
                    budget.mark("tie",i+1,chosen,m);
                    visit(b,i,m);
                    history.reset();
                }
            }
            b.play(turn,chosen);
        }
    };
    if (!options.complete || answer.line.surplus) {
        if (options.complete) {
            report.verdict = Verdict::Incomplete;
            report.findings.push_back({Finding::Surplus,total,{},-1,{}});
        }
        each_tie(pos,first,0,[&](const Board&,int i,Move m) {
            answer.accepted.push_back({Finding::DefenseChoice,i+1,m,total-i,{}});
        });
        answer.ties_checked = true;
        return;
    }
    if (main.empty()) {
        report.verdict = Verdict::Complete;
        answer.ties_checked = true;
        return;
    }
    VerifyOptions opt;
    opt.thematic = options.thematic;
    opt.find_line = true;
    const int offset = first==Defend;
    std::vector<Move> starts;
    if (first==Defend) {
        budget.mark("tie",1,main.front());
        Board root = pos;
        starts = optimal_moves(root,Defend,score(total),main.front());
        auto selected = std::find(starts.begin(),starts.end(),main.front());
        if (selected==starts.end()) throw Stop{"missing principal defense"};
        std::iter_swap(starts.begin(),selected);

        // Every continuation below has the checked root in its prefix.
        // A longer alternative returning to it is not an independent mate.
        auto prefix = std::make_shared<History>();
        int n = 0;
        if (auto old = history.prior) {
            for (int i=0; i<=old->end; ++i)
                prefix->add(n++,old->nodes[i].key,old->nodes[i].hand);
        }
        prefix->add(n,position_key(pos.key,Defend),pos.hand[Attack]);
        prefix->set(n);
        auto old = std::move(retraced);
        fresh_scores(pos);
        retraced = std::move(old);
        history.prior = std::move(prefix);
    } else starts.push_back({});

    Alternative pending;
    int checked_prefix = 0;
    struct Offset {
        Budget& budget;
        Offset(Budget& b, int offset) : budget(b) { b.line_offset = offset; }
        ~Offset() {
            budget.line_offset = 0;
            budget.candidate = nullptr;
            budget.initial_reply = {};
        }
    };
    auto examine = [&](Board b, std::vector<Move> line, int fixed, Verification& trial, Move reply) {
        Offset local(budget,offset);
        budget.candidate = &trial.line;
        budget.initial_reply = reply;
        bool ok = find_line(b,std::move(line),opt,trial,&pending,fixed,std::min(fixed,checked_prefix));
        if (!ok && (trial.findings.empty() || trial.findings.back().kind!=Finding::Alternative))
            throw Stop{"inconsistent continuation"};
        return ok;
    };
    auto choice = [&](int ply, Move move, const Notice* witness) {
        Notice f{Finding::DefenseChoice,ply,move,total-ply+1,{}};
        if (witness) {
            f.dual_ply = offset+witness->ply;
            f.dual = witness->move;
        }
        report.findings.push_back(std::move(f));
    };

    Board selected = pos;
    bool clean = false;
    std::vector<std::pair<Move,Notice>> rejected;
    for (Move reply : starts) {
        history.reset();
        Board b = pos;
        if (reply) {
            budget.mark("tie",1,main.front(),reply);
            b.play(Defend,reply);
        }
        Result line;
        if (!reply || reply==main.front()) line.pv.assign(main.begin()+offset,main.end());
        else exact_line(b,Attack,score(total-1),line);
        Verification trial;
        bool ok = examine(b,std::move(line.pv),0,trial,reply);
        if (!ok && reply) rejected.emplace_back(reply,trial.findings.back());
        if (!clean) {
            selected = b;
            clean = ok;
            report = std::move(trial);
            if (reply) main.front() = reply;
            std::copy(report.line.begin(),report.line.end(),main.begin()+offset);
        }
    }

    auto from_root = [&](Verification& v) {
        if (!offset) return;
        for (auto& f : v.findings) {
            ++f.ply;
            if (f.rejoin_to>0) ++f.rejoin_to;
        }
    };
    // Only now have all tied lines failed, including other first
    // replies to a checked root. A dual in one line alone could still
    // be 希望限定. Keep this witness if enumeration is interrupted.
    if (!clean && !options.historical) {
        report.verdict = Verdict::Incomplete;
        answer.partial_duals = true;
    }
    if (!clean) {
        // The last failed line is the one we display. The proof of its
        // suffix and the checks preceding its first dual are still valid.
        // Keep the same history epoch, including the GUI prefix.
        report.duals = 1;
        const int at = report.findings.back().ply-1;
        Move first_dual = report.findings.back().move;
        opt.find_line = false;
        opt.all_attacks = true;
        opt.dual_limit = options.dual_limit;
        // Historical extensions require the exact score before a dual
        // can be counted. A successful discount restarts this whole pass.
        opt.brief = !options.historical;
        try {
            Offset local(budget,offset);
            budget.mark("counterexample",at+1,report.line[at],first_dual);
            pending.explain(*this,report,opt.brief);
            history.set(-1);
            if (opt.dual_limit!=1) {
                Board b = selected;
                for (int j=0; j<at; ++j) b.play(Side(j&1),report.line[j]);
                TiedMoves common;
                for (int i=at; i>=0; i-=2) {
                    if (!alternatives(b,report.line,i,opt,report,&pending,&common,first_dual)) break;
                    if (!i) break;
                    first_dual = {};
                    b.undo(Defend,report.line[i-1]);
                    b.undo(Attack,report.line[i-2]);
                }
            }
        } catch (...) {
            from_root(report);
            throw;
        }
        answer.partial_duals = report.duals==opt.dual_limit;
    }
    from_root(report);
    if (offset) {
        // The selected first defence may have changed during verification.
        // It is now in the fixed prefix, so use the original root choices.
        for (Move m : starts) {
            if (m==main.front()) continue;
            auto it = std::find_if(rejected.begin(),rejected.end(),
                                   [&](const auto& r) { return r.first==m; });
            choice(1,m,clean && it!=rejected.end() ? &it->second : nullptr);
        }
    }
    // A tied defence changes the suffix, but an earlier check refuted
    // with the very same prefix is still refuted. Stop reusing work
    // at the first accepted alternative: its classification (e.g. a
    // reordering) can depend on the new suffix. verify_line still
    // rebuilds the entire history, including the chosen tied defence.
    if (clean) {
        checked_prefix = total-offset;
        for (const auto& f : report.findings)
            if (f.kind!=Finding::DefenseChoice)
                checked_prefix = std::min(checked_prefix,f.ply-1-offset);
    }
    auto record_tie = [&](const Board& b,int i,Move m) {
        Verification trial;
        if (clean) {
            Board child = b;
            child.play(Defend,m);
            Result tail;
            exact_line(child,Attack,score(total-i-1),tail);
            std::vector<Move> line(main.begin()+offset,main.begin()+i);
            line.push_back(m);
            line.insert(line.end(),tail.pv.begin(),tail.pv.end());
            if (!examine(selected,std::move(line),i+1-offset,trial,offset ? main.front() : Move{})) {
                choice(i+1,m,&trial.findings.back());
                return;
            }
        }
        choice(i+1,m,nullptr);
    };
    auto list_ties = [&] { each_tie(selected,Attack,offset,record_tie); };
    // The verdict never depends on this pass. Retain inexpensive
    // already proved ties without delaying a requested early exit.
    if (answer.partial_duals) answer.ties_checked = try_nodes(65'536,list_ties);
    else {
        list_ties();
        answer.ties_checked = true;
    }
    report.verdict = clean ? Verdict::Complete : Verdict::Incomplete;
}
}  // namespace tsume
