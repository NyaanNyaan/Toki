#include "engine.hpp"
#include "king_return.hpp"

namespace tsume {
using namespace search;

// On an open board a short horizon can still have a very large
// branching factor. Compare the checks individually when the whole
// window stalls. A physical escape excludes even a mate with surplus
// and can be reused by the subsequent search for longer duals.
bool Solver::Impl::open_siblings(const Board& root, Move main, int target) {
    assert(!joint && !replaying && rules!=Rules::Legal &&
           history.end<0 && !history.watch && retraced.empty());
    bool fits = false;
    if (try_nodes(32'000'000,[&] {
        Board b = root;
        fits = can(b,Attack,target,0);
    })) return !fits;
    MoveList checks;
    window_moves(root,Attack,checks);
    // A slider in hand and many checking drops produce broad trees
    // even with only ten or twelve checks left. Trial results are for
    // this score only. In particular, they cannot exclude longer duals.
    const bool wide = !history.restricted() && !history.prior &&
                      target>=score(20) && target<=score(36) && checks.size>=14 &&
                      nonpawn_count(root.hand[Attack])>=4 &&
                      (root.hand[Attack] & (field(Bishop)|field(Rook))) &&
                      count(root.occupied)<=18;
    auto trial = wide ? std::make_unique<Impl>(int(std::min<std::size_t>(
        64,table.maximum*sizeof(Bucket)>>20))) : nullptr;
    auto compare = [&](const Board& pos, std::uint16_t& reply) -> std::optional<bool> {
        auto& e = *trial;
        e.start(pos,budget.limits,true,rules);
        e.direct_window = true;
        e.wide_window = std::make_unique<WideOrder>();
        TrialBudget charge(budget,e.budget);

        // A board interposition which is certainly not exempt can
        // replace a long list of possible drops. Split again after it,
        // but require a separate disproof of *every* following check.
        MoveList replies;
        pos.generate(Defend,replies);
        // A defence with few promising checks at a short horizon often
        // resists at the full horizon too. Probe the ordinary evasions
        // first, without distributing a deep search over all of them.
        // A flight can lose its advantage with just two more plies.
        // Always verify it at the original threshold. A drop or a lone
        // moving block may have zero cost and cannot take this shortcut.
        if (target>=score(22) && replies.size>=2) {
            struct Candidate { Move move; std::uint64_t work; };
            std::vector<Candidate> choices;
            for (Move d : replies) {
                if (d.is_drop() || pos.lone_interposition(d)) continue;
                Board q = pos;
                q.play(Defend,d);
                const auto before = e.budget.stats.nodes;
                bool fits = false;
                if (e.try_nodes(1'750'000,[&] { fits = e.can(q,Attack,score(13,true),0); })
                    && !fits)
                    choices.push_back({d,e.budget.stats.nodes-before});
            }
            std::stable_sort(choices.begin(),choices.end(),[](Candidate a, Candidate b) {
                return a.work<b.work;
            });
            for (auto c : choices) {
                Board q = pos;
                q.play(Defend,c.move);
                bool fits = false;
                if (!e.try_nodes(745'000'000,[&] { fits = e.can(q,Attack,target-4,0); })) break;
                if (!fits) {
                    reply = c.move.code;
                    return false;
                }
            }
        }
        if (replies.size>=9) for (Move d : replies) {
            if (!d.interposes() || pos.lone_interposition(d)) continue;
            Board b = pos;
            b.play(Defend,d);
            MoveList more;
            b.generate(Attack,more);
            if (more.size<12) continue;
            bool all = false;
            if (e.try_nodes(1'830'000'000,[&] {
                for (Move x : more) {
                    Board q = b;
                    q.play(Attack,x);
                    bool wins;
                    if (!e.try_nodes(440'000'000,[&] { wins = e.can(q,Defend,target-6,0); }) ||
                        wins) return;
                }
                all = true;
            }) && all) {
                reply = d.code;
                return false;
            }
            break;
        }
        Board b = pos;
        bool wins;
        if (e.try_nodes(650'000'000,[&] { wins = e.can(b,Defend,target-2,0,&reply); }))
            return wins;
        return {};
    };
    bool all = true;
    for (Move x : checks) {
        if (x==main) continue; // The suffix already has its exact score.
        auto active = budget.trial(root,x);
        Board q = root;
        q.play(Attack,x);
        Key key = position_key(q.key,Defend);
        Hand h = q.hand[Attack];
        if (history.banned(key,h)) continue;
        auto known = at_limit(key,h,Defend,target-2,1,1);
        if (known.nomate()) continue;
        if (known.mate()) return false;
        if (trial) {
            std::uint16_t reply = 0;
            if (auto wins = compare(q,reply)) {
                if (*wins) return false;
                auto loss = Value::lose(0);
                loss.len = std::uint16_t(target); // strictly above target-2
                loss.best = reply;
                store_limit(key,h,target-2,loss,65535);
                continue;
            }
        }
        if (try_nodes(1'800'000,[&] {
            Board b = q;
            fits = can(b,Defend,target-2,0);
        })) {
            if (fits) return false;
            continue;
        }
        // The private trial ignores the whole preceding line. Even
        // if a later check evicts this disproof, a different prefix
        // cannot turn it into a winning alternative on pass two.
        if (std::any_of(open_escapes.begin(),open_escapes.end(),
                        [&](const Board& p) { return same_position(p,q); })) continue;
        if (Move d = tactical_escape(q,true)) {
            if (open_escapes.size()<128) open_escapes.push_back(q);
            auto loss = Value::lose(h);
            loss.best = d.code;
            save(key,loss,0,1'000'000);
        } else all = false;
    }
    return all;
}

// When the king has to take back a major piece, the attacker can
// often check with the captured man immediately. Split at that
// drop. A reply must refute every following check independently,
// including any check that spends a different piece in hand.
bool Solver::Impl::recapture_escape(const Board& pos, int captured, bool nested) {
    MoveList replies;
    pos.generate(Defend,replies);
    if (!nested && (replies.size!=1 || replies.moves[0].before!=King ||
                    !replies.moves[0].capture)) return false;
    if (replies.size>12) return false;
    for (Move reply : replies) {
        Board q = pos;
        q.play(Defend,reply);
        auto known = raw_value(q,Attack);
        if (!known.solved() && nested && replies.size>1)
            known = scout(q,Attack,0,45'000,Inf);
        if (known.nomate()) return true;
        if (known.mate()) continue;
        MoveList checks;
        q.generate(Attack,checks);
        bool all = true;
        for (Move x : checks) {
            Board child = q;
            child.play(Attack,x);
            int effort = nested ? 18'500'000 :
                         x.is_drop() && x.before==captured ? 270'000 : 10'000'000;
            auto v = scout(child,Defend,0,effort,Inf);
            if (v.nomate()) continue;
            if (nested || v.mate() || !recapture_escape(child,captured,true)) {
                all = false;
                break;
            }
        }
        if (all) return true;
    }
    return false;
}

// On a long line a slider drop can change squares or be delayed by
// one or two check-reply pairs. Try the recorded defences first, in
// any order. Only their legality and independently proved bounds matter.
bool Solver::Impl::resist_siblings(const Board& root, std::span<const Move> recorded, int at, int target) {
    const auto line = recorded.subspan(at);
    assert(!joint && !replaying && rules!=Rules::Legal &&
           history.end<0 && !history.watch && retraced.empty() && line.size()>=6);
    bool exchange = false;
    auto free_resisted = [&](Board& q, Move d, int limit) {
        bool shared;
        auto v = free_capture(q,d,limit,0,Inf,Inf,0,shared);
        return v.nomate() && !v.conditional();
    };
    // A shortest solution cannot improve on itself by returning to
    // the root at a strictly shorter horizon. Disprove every deviation
    // and every free capture before making that inference. No bound on
    // the intermediate positions may depend on the return argument.
    auto holds = [&](std::span<Board> boards, std::span<const Move> moves) {
        exchange |= moves.size()>4;
        for (int j=int(moves.size())-1; j>=2; --j) {
            Board& b = boards[j];
            if (j&1) {
                if (moves[j].is_drop() && !free_resisted(b,moves[j],target-2*j))
                    return false;
                continue; // Board replies cannot be exempt interpositions.
            }
            MoveList checks;
            window_moves(b,Attack,checks);
            for (Move m : checks) {
                if (m==moves[j]) continue;
                Board child = b;
                child.play(Attack,m);
                Move next = moves[j+1];
                if (next.before==King && next.capture && next.to()==m.to() &&
                    captured_into(child,next,boards[(j+2)%moves.size()])) continue;
                if (can(child,Defend,target-2*(j+1),0)) return false;
            }
        }
        return true;
    };
    auto prove = [&](auto&& self, const Board& pos, int limit, unsigned used) -> bool {
        MoveList checks;
        window_moves(pos,Attack,checks);
        for (Move x : checks) {
            // The caller has already proved the precise score of the
            // principal continuation, including the surplus bit.
            if (!used && x==line.front()) continue;
            Board q = pos;
            q.play(Attack,x);
            Key key = position_key(q.key,Defend);
            Hand hand = q.hand[Attack];
            if (history.banned(key,hand)) continue;
            auto known = at_limit(key,hand,Defend,limit-2,1,1);
            if (known.nomate()) continue;
            if (known.mate()) return false;

            if (!used && (king_return(pos,x,holds) ||
                          drop_return(pos,x,recorded,at,history,holds))) continue;

            auto resist = [&](int i) {
                MoveList legal;
                window_moves(q,Defend,legal);
                Move d = legal.find(line[2*i+1].code);
                if (!d || (!d.is_drop() && q.lone_interposition(d))) return false;
                Board z = q;
                z.play(Defend,d);
                auto child = at_limit(position_key(z.key,Attack),hand,Attack,limit-4,1,1);
                if (child.mate()) return false;
                unsigned more = used | (1u<<i);
                if (!child.nomate() && (more==7 || !self(self,z,limit-4,more))) return false;
                if (d.is_drop()) {
                    // A genuine resistance needs both the real move and
                    // the zero-cost captures to exceed the target. Include
                    // the extra option for a short king recapture as well.
                    if (!free_resisted(q,d,limit-2)) return false;
                }
                auto low = Value::lose(0);
                low.len = std::uint16_t(limit);
                low.best = d.code;
                store_limit(key,hand,limit-2,low,65535);
                return true;
            };
            bool held = false;
            for (int i=0; i<3 && !held; ++i) {
                Move a = line[2*i];
                if (!(used & (1u<<i)) && x.before==a.before &&
                    (x.promotes()==a.promotes() || line[2*i+1].capture) &&
                    ((x.is_drop() && a.is_drop()) || x.to()==a.to()))
                    held = resist(i);
            }
            if (!held && can(q,Defend,limit-2,0)) return false;
        }
        return true;
    };
    bool held = false;
    // At the head of a long composition there are few neighbouring
    // positions left to amortise the cost of a joint lower bound.
    const int allowance = at<=20 && line.size()>=128 ? 40'000'000 : 12'000'000;
    auto run = [&] { held = prove(prove,root,target,0); };
    if (!try_nodes(allowance,run) && exchange)
        try_nodes(84'000'000,run);
    return held;
}

// Check a proposed permutation of a verified line. A lower bound
// starts at the first *exact* rejoin. Work backwards. At each check
// disprove every other check; at each reply exclude all the virtual
// captures of a drop. A path alone supplies no bound on its prefix.
bool Solver::Impl::resist_route(Board original, std::span<const Move> line,
                                std::span<Move> plan, int until) {
    assert(!history.restricted() && history.verified && rules!=Rules::Legal &&
           !joint && !replaying && !history.watch && retraced.empty() &&
           line.size()==plan.size() && until+6<=int(line.size()));
    Board pos = original;
    std::vector<Board> path;
    path.reserve(until);
    for (int i=0; i<until; ++i) {
        Side side = Side(i&1);
        budget.visit(0,&pos);
        MoveList legal;
        pos.generate(side,legal);
        Move m = legal.find(plan[i].code);
        if (!m) return false;
        plan[i] = m;
        path.push_back(pos);
        pos.play(side,m);
        original.play(side,line[i]);
        if (same_position(pos,original)) break;
    }
    if (!same_position(pos,original)) return false;
    // The caller needs the value of the attack after the block.
    // An upper bound for the initial check is already known.
    for (int i=int(path.size())-1; i>=2; --i) {
        Side side = Side(i&1);
        Board& b = path[i];
        Key k = position_key(b.key,side);
        Hand h = b.hand[Attack];
        int target = score(int(line.size())-i)-1;
        auto known = at_limit(k,h,side,target,1,1);
        if (known.nomate()) continue;
        if (known.mate()) return false;
        Move m = plan[i];
        if (side==Defend) {
            if (m.is_drop()) {
                bool shared;
                auto v = free_capture(b,m,target,0,Inf,Inf,0,shared);
                if (!v.nomate() || v.conditional()) return false;
            } else if (b.lone_interposition(m)) return false;
        } else if (!resist_siblings(b,plan,i,target) && can(b,Attack,target,0)) {
            return false;
        }
        auto low = Value::lose(0);
        low.len = std::uint16_t(target+2);
        if (side==Defend) low.best = m.code;
        store_limit(k,h,target,low,65535);
    }
    return true;
}

// A shortened line can require a very different proof for each check.
// If the common search stalls, give the regular responses their own
// windows. An unproved response never counts as an escape, even when
// every other trial succeeded. With a nonempty line the caller has
// already proved that its first move costs target+1, so that move
// alone cannot meet the stricter bound.
bool Solver::Impl::split_attack(const Board& b, int target, std::span<const Move> line,
                                std::uint16_t* witness, int depth) {
    assert(!joint && !history.restricted() && rules!=Rules::Legal);
    const Key key = position_key(b.key,Attack);
    const Hand hand = b.hand[Attack];
    if (depth) {
        auto prior = at_limit(key,hand,Attack,target,1,1);
        if (prior.solved()) return prior.mate();
    }
    Board copy = b;
    const bool sparse = !wide_window && !history.restricted() && !checking_retraces &&
                        retraced.empty() && count(b.occupied)<24;
    // In a sparse position a single stubborn check can keep the
    // remaining king flights out of the search for a very long time.
    // Only split a deeper window if a large shared search has stalled.
    const bool deep = depth>=3 && depth<=5 && sparse && target>=score(26);
    if ((depth>2 && !deep) || target<score(16)) return can(copy,Attack,target,0,witness);
    const auto begin = budget.stats.nodes;
    bool fits = false;
    // Numerous checking drops benefit from sharing the first search.
    // After splitting them, try each king flight comparatively cheaply
    // before committing to the expensive ones.
    // On a sparse board with little left in hand, a chain of checks
    // can share most of the escape proof. Let the first search finish
    // a short escape probe before splitting it into separate replies.
    const bool chase = sparse && nonpawn_count(hand)<=1;
    const int initial = chase ? 9'000'000 : 5'500'000;
    const bool patient = deep || (sparse && target>=score(31));
    const int trial = patient ? 4'000'000 : 800'000;
    const int shared = deep ? 100'000'000 : depth ? 6'000'000 : initial;
    if (try_nodes(shared,[&] {
        fits = can(copy,Attack,target,0,witness);
    })) return fits;

    auto finish = [&](Move m) {
        if (witness) *witness = m.code;
        // The top level omits a previously checked move. Its caller
        // will store an exact score once both inequalities hold.
        if (line.empty()) {
            auto outcome = m ? Value::win(0,target+1,m.code) : Value::lose(0);
            if (!m) outcome.len = std::uint16_t(target+2);
            store_limit(key,hand,target,outcome,budget.stats.nodes-begin);
        }
        return bool(m);
    };
    MoveList checks;
    window_moves(b,Attack,checks);
    for (Move x : checks) {
        if (!line.empty() && x==line.front()) continue;
        auto active = budget.trial(b,x);
        Board q = b;
        q.play(Attack,x);
        const auto start = budget.stats.nodes;
        const Key child = position_key(q.key,Defend);
        const Hand h = q.hand[Attack];
        auto known = at_limit(child,h,Defend,target-2,1,1);
        if (known.nomate()) continue;
        if (known.mate()) return finish(x);
        if (depth && try_nodes(patient ? 3'000'000 : trial,[&] {
            Board v = q;
            fits = can(v,Defend,target-2,0);
        })) {
            if (fits) return finish(x);
            continue;
        }

        // Only ordinary replies supply unconditional lower bounds.
        MoveList replies;
        auto control = q.evasions(replies);
        Move* end = std::remove_if(replies.begin(),replies.end(),[&](Move d) {
            return d.is_drop() || q.lone_interposition(d) || longer_reply(q,d);
        });
        auto priority = [&](Move d) {
            // Try a possible reversal of two move pairs first. Even
            // when this reaches the verified suffix, all other checks
            // in the intermediate position remain to be examined.
            int bonus = line.size()>=4 && x==line[2] && d==line[3] ? 1000 : 0;
            if (d.code==known.best) bonus += 100;
            if (d.capture) bonus += 12;
            if (d.before==King) bonus += 1+2*q.flight_count(d.to(),control);
            return bonus;
        };
        std::stable_sort(replies.begin(),end,[&](Move d, Move f) {
            return priority(d)>priority(f);
        });

        Move escape{};
        const bool distant = deep && x.is_drop() && distance(x.to(),q.king[Defend])>=3;
        // A distant interposition can also prove resistance if BOTH
        // tests fail. Either an earlier reply already exceeds the
        // target, or the virtual capture exceeds that reply, making
        // this a real block. The adjacent square has an additional
        // short-recapture rule, so it cannot supply this certificate.
        auto try_blocks = [&](int allowance) {
            MoveList blocks;
            q.generate(Defend,blocks);
            int tried = 0;
            Bits tested = 0, skip = 0;
            for (Move d : blocks) {
                if (!d.is_drop() || distance(d.to(),q.king[Defend])<2) continue;
                const Bits square = bit(d.to());
                if (skip & square) continue;
                if (!(tested & square)) {
                    tested |= square;
                    Board test = q;
                    bool free = false;
                    if (!try_nodes(CheckScout,[&] { free = neutral(test,d,target-2,0); }) || free) {
                        skip |= square;
                        continue;
                    }
                }
                Board next = q;
                next.play(Defend,d);
                if (try_nodes(allowance,[&] { fits = can(next,Attack,target-4,0); }) && !fits) {
                    escape = d;
                    return;
                }
                if (++tried==2) return;
            }
        };
        // Each block trial can probe two different interpositions.
        // Leave time to revisit unresolved flights. If neither a flight
        // nor a block refutes the check, run the full test below.
        const int extra = deep && !distant ? 64*trial : 0;
        const int block_trial = 3*trial;
        const int block_final = 24*trial;
        for (int run : {trial,4*trial,16*trial,extra,0}) {
            Move* pending = replies.begin();
            bool limited = run && (end>pending+1 || distant);
            if (distant && (!limited || run==4*trial)) {
                try_blocks(limited ? block_trial : block_final);
                if (escape) break;
            }
            if (deep && run==16*trial) {
                // Captures and transposition hints have had two tries.
                // Give flights towards open space a chance as well.
                auto room = [&](Move d) {
                    if (d.before!=King) return -1;
                    int f = file(d.to()), r = rank(d.to());
                    int centre = std::min(f,8-f)+std::min(r,8-r);
                    return 2*centre+q.flight_count(d.to(),control);
                };
                std::stable_sort(replies.begin(),end,[&](Move a, Move b) { return room(a)>room(b); });
            }
            for (auto it=replies.begin(); it!=end; ++it) {
                Board next = q;
                next.play(Defend,*it);
                if (limited) {
                    if (!try_nodes(run,[&] { fits = can(next,Attack,target-4,0); })) {
                        *pending++ = *it;
                        continue;
                    }
                } else fits = split_attack(next,target-4,{},nullptr,depth+1);
                if (!fits) {
                    escape = *it;
                    break;
                }
            }
            end = pending;
            if (escape || !limited) break;
            if (end==replies.begin()) {
                if (distant) try_blocks(block_final);
                break;
            }
        }
        if (escape) {
            auto low = Value::lose(0);
            low.len = std::uint16_t(target);
            low.best = escape.code;
            store_limit(child,h,target-2,low,budget.stats.nodes-start);
        } else if (can(q,Defend,target-2,0)) return finish(x);
    }
    return finish({});
}

// Look for a short certificate against a stubborn defence. A forcing
// check followed by promotion of a major piece may open a new line.
// The first check must have exactly one legal reply. Prove the second
// against *every* evasion before backing up any upper bound.
void Solver::Impl::forcing_checks(const Board& b, int target, std::uint64_t until) {
    struct Plan { Move first, only, second; int priority; };
    std::vector<Plan> plans;
    MoveList checks;
    b.generate(Attack,checks);
    for (Move x : checks) {
        Board q = b;
        q.play(Attack,x);
        if (at_limit(position_key(q.key,Defend),q.hand[Attack],Defend,target-2,1,1).solved())
            continue;
        MoveList replies;
        q.generate(Defend,replies);
        if (replies.size!=1) continue;
        const Move d = *replies.begin();
        q.play(Defend,d);
        MoveList seconds;
        q.generate(Attack,seconds);
        for (Move y : seconds) {
            if (!y.promotes() || (y.before!=Bishop && y.before!=Rook)) continue;
            int priority = 2*(y.capture!=0)+(number(q.hand[Attack],Gold)!=0);
            plans.push_back({x,d,y,priority});
        }
    }
    std::stable_sort(plans.begin(),plans.end(),[](const Plan& a, const Plan& c) {
        return a.priority>c.priority;
    });
    for (auto [x,d,y,priority] : plans) {
        auto now = budget.stats.nodes;
        if (now>=until) break;
        auto active = budget.trial(b,x);
        Board q = b;
        q.play(Attack,x);
        const Hand h = q.hand[Attack];
        const Key k1 = position_key(q.key,Defend);
        q.play(Defend,d);
        const Key k2 = position_key(q.key,Attack);
        if (at_limit(k2,h,Attack,target-4,1,1).nomate()) continue;
        q.play(Attack,y);
        int allowance = int(std::min<std::uint64_t>(125'000'000,until-now));
        bool fits = false;
        bool finished = try_nodes(std::min(20'000'000,allowance),[&] {
            Board v = q;
            fits = can(v,Defend,target-6,0);
        });
        if (!finished && allowance>20'000'000) {
            // A sibling may have occupied both tables with hard
            // estimates. Keep a bounded number of exact suffix scores
            // for later, but run the retry entirely on fresh tables.
            std::vector<Interval> solved;
            for (std::size_t i=0; i<=bounds.mask && solved.size()<MaxPly; ++i) {
                const auto& e = bounds.data[i];
                if (e.effort==65535 && e.low==e.high) solved.push_back(e);
            }
            table.reset(true);
            bounds.reset(bounds.capacity*sizeof(Interval));
            path.clear();
            path.next = 0;
            budget.new_pass();
            finished = try_nodes(allowance-20'000'000,[&] {
                fits = can(q,Defend,target-6,0);
            });
            for (const auto& v : solved) {
                auto& dst = bounds.get(v.key,v.hand);
                if (!dst.effort) ++bounds.used;
                dst = v;
            }
        }
        if (!finished || !fits) continue;
        auto save = [&](Key k, Hand hand, int value, Move m) {
            store_limit(k,hand,value,Value::win(0,value+1,m.code),65535);
        };
        save(k2,h,target-4,y);
        save(k1,h,target-2,d);
        save(position_key(b.key,Attack),b.hand[Attack],target,x);
        return;
    }
}

// A long physical proof can contain only a few overlong variations.
// Reopen those variations before comparing the entire tree at the
// requested horizon. An independent retry changes the influence of
// unresolved siblings. Neither trial can rule out a shorter win.
bool Solver::Impl::sparse_upper(const Board& b, int target) {
    if (target<score(29,true) || target>=score(48) || count(b.occupied)>6 ||
        nonpawn_count(b.hand[Attack])<5 || rules==Rules::Legal || history.restricted() ||
        joint || history.watch || checking_retraces ||
        !retraced.empty() || table.maximum*sizeof(Bucket)>(512u<<20))
        return false;
    for (PN cap : {8u,512u}) {
        bool fits = false;
        try_nodes(cap==8 ? 55'000'000 : 142'000'000,[&] {
            fits = repair_strategy(b,{},target,-1,cap);
        });
        if (fits) return true;
    }
    return false;
}

bool Solver::Impl::split_defence(Board& b, int target, std::uint16_t* witness) {
    assert(!joint && !history.restricted() && rules!=Rules::Legal);
    bool fits = false;
    if (try_nodes(1'300'000,[&] {
        Board q = b;
        fits = can(q,Defend,target,0,witness);
    })) return fits;

    MoveList replies;
    b.generate(Defend,replies);
    if (count(b.occupied)<=6 && nonpawn_count(b.hand[Attack])>=5) {
        // A piece dropped onto a checking ray can be more expensive
        // than all king flights combined. Treat each legal drop as a
        // real reply. Failures still need the complete test below.
        for (Move d : replies) {
            auto active = budget.trial(b,d);
            Board q = b;
            q.play(Defend,d);
            Key key = position_key(q.key,Attack);
            Hand hand = q.hand[Attack];
            if (at_limit(key,hand,Attack,target-2,1,1).solved()) continue;
            if (sparse_upper(q,target-2))
                store_limit(key,hand,target-2,Value::win(0,target-1),65535);
        }
    }
    const auto until = budget.stats.nodes+215'000'000;
    for (Move d : replies) {
        if (d.is_drop() || b.lone_interposition(d)) continue;
        auto active = budget.trial(b,d);
        Board q = b;
        q.play(Defend,d);
        if (at_limit(position_key(q.key,Attack),q.hand[Attack],Attack,target-2,1,1).solved())
            continue;
        forcing_checks(q,target-2,until);
        if (budget.stats.nodes>=until) break;
    }
    // Use any new proof as a bound. Even a successful probe covers
    // only one response, so repeat the complete test.
    return can(b,Defend,target,0,witness);
}
}  // namespace tsume
