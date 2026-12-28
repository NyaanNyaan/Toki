// Shared by solver and Toki. One search for either side to move.
// The specializations change legality, history bookkeeping and search order.
// Suggestions affect the first visit only. Neither the position key
// nor any result depends on the contents of this move-ordering cache.
struct search::CheckHints {
    static constexpr int Window = 12;
    // Within this search only, estimate the success rate of replies
    // with similar mobility. Learn from completed children. This affects
    // their initial ordering and proof numbers, never legality or bounds.
    // The score changes only when a child is solved. Several children
    // share a sample, so do the division once at that update.
    struct Sample {
        std::uint16_t wins, visits;
        std::int8_t rating;
        void add(bool win) {
            if (visits>=1024) { visits >>= 1; wins >>= 1; }
            wins += win;
            ++visits;
            rating = std::int8_t((32*wins+256)/(visits+16)-16);
        }
        int score() const { return rating; }
    };
    Sample history[1<<14]{};
    template<Side S>
    Sample& family(int n, Move m, int open) {
        const unsigned flags = m.after()+16*m.is_drop()+32*(m.capture!=0);
        const unsigned volume = std::bit_width(unsigned(n));
        return history[(S<<13)+(volume<<9)+(std::min(open,7)<<6)+flags];
    }

    std::uint64_t assess = 0;
    // At the first checkpoint change the aggregation rule. At the
    // second, widen the interposition queues for expensive subtrees.
    std::uint64_t checkpoint = UINT64_MAX;
    enum Phase { Smooth, Linear, Wide } phase = Smooth;
    // In the final pass expose the next drop when the preceding
    // one has been visited and the geometric mean of its two
    // estimates reaches 48. This never closes an unresolved queue.
    bool widen_blocks(const Value& v) const {
        return phase==Wide && v.best && std::uint64_t(v.pn)*v.dn>=48*48;
    }
    template<Side S>
    PN cost(PN d, PN p) const {
        if (d==1) return 1; // both costs round up
        return phase==Smooth ? smooth_cost<S>(d,p) : linear_cost<S>(d,p);
    }
    template<Side S>
    PN bound(PN limit, PN total, PN residual, PN d, PN p) const {
        return phase==Smooth ? smooth_bound<S>(limit,total,residual,d,p)
                             : linear_bound<S>(limit,total,residual,d,p);
    }

    Key slots[1<<17]{};
    Bits nearby[81]{};

    // Recent checking moves, irrespective of interposed pieces.
    static Key index(int king, const Move* path) {
        Key k = king+1;
        for (int i=0; i<Window; i+=2) k = k*1000033+path[i].code;
        return k*0x1e0507792d555565ULL ^ ((k>>2)*0x3d52b541e372c351ULL);
    }
    void start_local() {
        std::fill_n(slots,1<<16,Key{});
        for (int k=0; k<81; ++k)
            for (int i=0; i<81; ++i)
                if (i!=k && distance(k,i)<=2) nearby[k] |= bit(i);
    }
    // King, flight squares and all men within two squares of the king.
    Key local(const Board& b, int king, Bits flights) const {
        Key k = Key(king+1)^Key(flights)^(Key(flights>>64)*0xc124bd34d8f95149ULL);
        Bits men = b.occupied&nearby[king];
        while (men) {
            int sq = pop(men);
            k ^= table::zobrist[b.cell[sq]][sq];
        }
        return (k^(k>>31))*0x9745d6236f65b24fULL;
    }
    std::uint16_t read(Key k, bool tactical) const {
        Key entry = slots[k>>(tactical ? 48 : 47)];
        return (entry & ~Key(65535))==(k<<16) ? std::uint16_t(entry) : 0;
    }
    void put(Key k, std::uint16_t check, bool tactical) {
        slots[k>>(tactical ? 48 : 47)] = (k<<16)|check;
    }
};

namespace {
// Distance is needed for every check and interposition, including
// those that are only ordered and never played.
inline const auto square_distance = [] {
    std::array<std::array<unsigned char,81>,81> d{};
    for (int a=0; a<81; ++a)
        for (int b=0; b<81; ++b)
            d[a][b] = static_cast<unsigned char>(distance(a,b));
    return d;
}();

template<class Budget>
inline void account(Budget& budget, int depth, const Board& b) {
    if constexpr (requires { budget.visit(depth,&b); }) budget.visit(depth,&b);
    else budget.visit(depth);
}

template<class Budget>
inline void report_estimate(Budget& budget, int ply, PN p, PN d, PN tp, PN td) {
    if constexpr (requires { budget.progress.root_min; }) {
        if (!ply || (tp==Inf && td==Inf)) [[unlikely]]
            budget.progress.root_min = std::min(p,d);
    }
}

template<class Engine>
inline void dependency(Engine& e, Value& v, Key k, Hand h) {
    if constexpr (requires { e.shared_ply; }) {
        if (e.shared_ply)
            v.hi = std::max(v.hi,e.branch_line->dependency(k,h));
    }
}
}  // namespace

template<Side S, Solver::Impl::Pass P>
Value Solver::Impl::dfpn(Board& b, int ply, PN thp, PN thd, bool symmetric,
                               CheckHints* hints) {
    constexpr bool tactical = P==Pass::Tactical;
    constexpr bool main = P==Pass::Main;
    constexpr bool split = main;
    constexpr bool atk = S==Attack;
    constexpr PN divisor = 4;
    constexpr Side them = other(S);
    constexpr bool direct = P==Pass::Direct;
    constexpr bool irregular = P==Pass::Virtual;
    const bool restricted = !direct && history.restricted();
    const auto begin = budget.stats.nodes;
    const int depth = ply+frame_offset;
    account(budget,depth,b);
    // Continue the pilot for narrow trees. At this checkpoint a
    // balanced binary tree reaches 15 plies. Look for triple that depth.
    if constexpr (tactical)
        if (budget.stats.nodes==hints->assess && budget.stats.depth<45)
            throw Stop{"wide tree"};
    if (!((begin-budget.origin.nodes)&4095) && table.used>3*table.mask && table.mask+1<table.capacity)
        table.grow();
    auto key = position_key(b.key,S);
    const Hand h = b.hand[Attack];
    const int king = b.king[Defend];
    if (!ply) {
        symmetric = !irregular && !frame_offset && !history.watch &&
                    (direct || !restricted || fold_checks) && b.symmetric();
    }
    Bits control = 0, flights = 0;
    if constexpr (atk) {
        if constexpr (direct) b.generate(S,generated);
        else generate(b,S,generated);
        if (symmetric) generated.fold_mirrors();
        if constexpr (irregular) {
            if (ply && search_path[ply-1].is_drop()) {
                int to = search_path[ply-1].to();
                key ^= after_block(to);
                const int n = generated.size;
                for (int i=0; i<n; ++i) {
                    Move m = generated.moves[i];
                    if (m.to()!=to) continue;
                    m.code |= VirtualCapture;
                    generated.add(m);
                }
            }
        }
    } else {
        generated.size = 0;
        control = b.evasions(generated,true);
        if constexpr (!direct) {
            if (history.watch) history.inspect_moves(b,S,generated);
            exclude(b,S,generated);
            if (irregular || history.prefix_probe()) filter_retraces(b,generated,ply);
        }
    }

    const int n = generated.size;
    if constexpr (atk) {
        if (n>1) {
            Move m = b.mate_one(generated,&flights);
            if (m && (!restricted || history.prefix_probe() ||
                      !history.banned(position_key(b.key_after(S,m),Defend),b.hand_after(S,m)))) {
                b.play(S,m);
                Value win = Value::win(required_before(need_for_blocks(b),m),1,m.code);
                if constexpr (!direct) {
                    const Key child = position_key(b.key,Defend);
                    dependency(*this,win,key,h);
                    dependency(*this,win,child,b.hand[Attack]);
                    if (restricted) {
                        if (!transfer_prefix_wins()) win.hand = h;
                        else if (history.prefix_board(key) || history.prefix_board(child)) {
                            win.hi = 1;
                            win.hand = h;
                        }
                    }
                }
                b.undo(S,m);
                save(key,win,ply,1);
                return win;
            }
        }
    }
    // An immediate mate needs no child probes. Generate the keys only
    // after that test, before looking up the first move.
    for (int i=0; i<n; ++i) {
        const auto m = generated.moves[i];
        auto k = position_key(b.key_after(S,m),them);
        if (irregular && !atk && m.is_drop()) k ^= after_block(m.to());
        child_keys[i] = k;
        if constexpr (split) {
            const Hand child = atk ? b.hand_after(S,m) : h;
            if (child) __builtin_prefetch(&table.get(estimate_key(k,child)),0,1);
        }
        __builtin_prefetch(&table.get(k),0,1);
    }
    auto* items = frame(depth).children(n);
    path.push(ply,key,h,table);
    Value r;
    Key context = 0;
    std::uint16_t suggestion = 0;
    int preferred = -1;
    if constexpr (atk && tactical) {
        if (ply>=CheckHints::Window) {
            context = CheckHints::index(king,search_path+ply-CheckHints::Window);
            suggestion = hints->read(context,true);
        }
    } else if constexpr (atk && main) {
        if (n>1) {
            context = hints->local(b,king,flights);
            suggestion = hints->read(context,false);
        }
    }
    // Each delayed move has one strictly earlier predecessor. An
    // unresolved list therefore always has a visible member. Keep
    // all moves for the subsequent proof and hand computation.
    static_assert(MaxMoves < (1<<15));
    int last_block[9]{};
    int square = -1, group = 0;
    const PN thMin = atk ? thp : thd, thSum = atk ? thd : thp;
    for (int i=0; i<n; ++i) {
        const Move m = generated.moves[i];
        const Hand hand = atk && !(irregular && (m.code & VirtualCapture)) ? b.hand_after(S,m) : h;
        auto v = probe_child(child_keys[i],hand,ply+1,1,m,restricted);
        if (atk ? v.mate() : v.nomate()) {
            r = one_child<S,irregular>(b,Item{m,v,0},ply);
            goto done;
        }
        if (v.solved()) {
            items[i] = {m,v,0};
            continue;
        }
        if constexpr (split) {
            // A pilot may have left an older estimate in the board
            // bucket. Prefer newer entries from the hand bucket. With
            // no pieces in hand both keys are identical.
            if (hand) {
                const Key open = estimate_key(child_keys[i],hand);
                if (table.possible(open)) {
                    const auto& bucket = table.get(open);
                    for (unsigned mask=bucket.matches(open); mask; mask &= mask-1) {
                        auto e = bucket.read(std::countr_zero(mask));
                        if (e.empty() || e.type()!=Slot::Open || e.hand()!=hand) continue;
                        v = e.read();
                        break;
                    }
                }
            }
        }
        const int dist = square_distance[king][m.to()];
        int priority = (m.capture ? 20 : 0) + (atk ? 4*m.promotes()-dist :
                                                 (m.before==King ? 8 : 0)-m.is_drop());
        int cost = 0;
        if constexpr (atk) {
            const int gap = m.after()==Knight ? 0 : std::max(0,dist-1);
            const Bits from = m.is_drop() ? 0 : bit(m.from());
            // At a vacant adjacent square the king can take a drop
            // exactly when that square was a flight before the check.
            // A zero mask may mean mate_one skipped the bulk test.
            const bool hanging = dist==1 && !m.capture &&
                (flights && m.is_drop() ? bool(flights & bit(m.to())) :
                 !(b.attackers(m.to(),Attack,b.occupied^bit(king)^from)&~from));
            if constexpr (tactical) {
                if (!v.best) v.pn = 1+((m.capture || m.promotes()) ? 0 : gap)+3*hanging;
                if (n>1 && m.code==suggestion && v.pn<=8) {
                    priority += 48;
                    if (!v.best) preferred = i;
                }
            } else {
                // Long checks invite blocks. An undefended contact check
                // can lose material. Keep the cost on the edge at re-entry.
                cost = main ? 2*gap+8*hanging : 3*gap;
                if (!v.best) {
                    const int open = count(Board::uncovered(flights,m));
                    v.pn = 1+gap+2*open+4*hanging;
                    if (main && n>1) {
                        const int rating = hints->family<S>(n,m,open).score();
                        priority += 3*rating/2;
                        v.pn += std::max(0,-rating/2);
                    }
                }
                v.pn = std::min(Inf-1,v.pn+cost);
                if (main && !v.best && m.code==suggestion) {
                    preferred = i;
                    priority += 64;
                    v.pn = 1;
                    cost = 0;
                }
            }
        } else if (!v.best) {
            const int open = m.before==King ? b.flight_count(m.to(),control) : dist;
            if (m.before==King) v.pn = std::max(1,open);
            if (main && n>1) {
                const int rating = hints->family<S>(n,m,open).score();
                priority += 3*rating/2;
                v.dn += std::max(0,-rating/2);
            }
        }
        int previous = 0;
        if constexpr (main) {
            if (n>1) {
                if constexpr (atk) {
                    // Only pair a legal promotion with its exact
                    // unpromoted counterpart. A later pawn-drop mate
                    // restriction can make declining promotion necessary.
                    if (i && !m.promotes() && (m.before==Bishop || m.before==Rook ||
                        m.before==Pawn || (m.before==Lance && rank(m.to())==1)) &&
                        items[i-1].move.code==(m.code | (1<<14)))
                        previous = i;
                } else if (m.is_drop()) {
                    // On the checking ray, each supported square has
                    // its own queue. All unsupported drops share one.
                    // Keep board moves visible, including moving blocks.
                    if (square!=m.to()) {
                        square = m.to();
                        const auto support = b.attackers(square,Defend) & ~bit(king);
                        group = support ? dist : 0;
                    }
                    previous = last_block[group];
                    last_block[group] = i+1;
                }
            }
        }
        items[i] = {m,v,(priority+128)+(cost<<8)+(previous<<16)};
    }
    for (;;) {
        PN best = Inf, second = Inf, largest = 0, chosen = 0, active = 0;
        int choice = -1, priority = -1;
        std::uint64_t sum = 0;
        // Offer a fresh prediction one first visit. Only a proved win
        // can end this OR node without inspecting the other checks.
        const bool follow = atk && preferred>=0;
        if (follow) {
            choice = preferred;
            preferred = -1;
            active = 1;
            best = items[choice].val.pn;
            largest = chosen = items[choice].val.dn;
            if constexpr (main) {
                sum = hints->cost<S>(chosen,best);
                largest = chosen-PN(sum);
            }
        } else for (int i=0; i<n; ++i) {
            const auto& x = items[i];
            const PN p = atk ? x.val.pn : x.val.dn, d = atk ? x.val.dn : x.val.pn;
            if (!d) continue;
            if constexpr (main) {
                const int previous = x.order>>16;
                if (previous) {
                    const auto& prior = items[previous-1].val;
                    if (!prior.solved() && (atk || !hints->widen_blocks(prior))) continue;
                }
            }
            // With one remaining board reply the tactical pass tries
            // that reply first. Failed replies always expose the next drop.
            if (tactical && !atk && x.move.is_drop() && active==1) break;
            ++active;
            if constexpr (main) {
                const PN c = hints->cost<S>(d,p);
                largest = std::max(largest,d-c);
                sum += c;
            } else {
                largest = std::max(largest,d);
                if constexpr (!tactical) sum += contribution<divisor>(d);
            }
            const int rank = x.order & 255;
            if (p<best || (p==best && (d>chosen || (d==chosen && rank>priority)))) {
                second = best;
                best = p;
                chosen = d;
                choice = i;
                priority = rank;
            } else second = std::min(second,p);
            // A single queue suffices for the preliminary and nested searches.
            if (!main && !atk && x.move.is_drop()) break;
        }
        if (!active) {
            r = all_children<S,irregular>(b,items,n,ply);
            break;
        }
        if constexpr (tactical) sum = active-1;
        else if constexpr (!main) sum -= contribution<divisor>(largest);
        const PN total = PN(std::min<std::uint64_t>(Inf-1,largest+sum));
        report_estimate(budget,ply,best,total,thMin,thSum);
        if (best>=thMin || total>=thSum || scheduled<P>() ||
            (main && budget.stats.nodes>=hints->checkpoint)) {
            r = Value::estimate(atk ? best : total,atk ? total : best,h);
            r.best = items[choice].move.code;
            break;
        }
        PN cut = std::min(thMin,widen(second));
        if constexpr (main) {
            // Spend more of the next visit in one child when the
            // opposite goal is cheap. Revisit close races more often.
            const PN margin = PN(std::uint64_t(atk ? 400 : 100)*best/(best+total));
            const auto next = second + std::uint64_t(second)*margin/100 + 1;
            cut = PN(std::min<std::uint64_t>(thMin,next));
            if (follow) cut = std::min<PN>(cut,5);
        }
        auto& item = items[choice];
        PN cue;
        if constexpr (tactical) cue = thSum==Inf ? Inf : thSum-(active-1);
        else if constexpr (main) cue = hints->bound<S>(thSum,total,largest,chosen,best);
        else cue = sum_bound<divisor>(thSum,total,largest,chosen);
        const int cost = (item.order>>8)&255;
        if (cut<Inf) cut -= cost;
        search_path[ply] = item.move;
        b.play(S,item.move);
        if (irregular && atk && (item.move.code & VirtualCapture)) b.give_back(raw(item.move.capture));
        item.val = dfpn<them,P>(b,ply+1,atk ? cut : cue,atk ? cue : cut,
                                symmetric && item.move==item.move.mirrored(),hints);
        if (irregular && atk && (item.move.code & VirtualCapture)) b.reclaim(raw(item.move.capture));
        b.undo(S,item.move);
        if constexpr (main) {
            if (n>1 && item.val.solved()) {
                const Move m = item.move;
                const int open = atk ? count(Board::uncovered(flights,m)) :
                                 m.before==King ? b.flight_count(m.to(),control) :
                                 square_distance[king][m.to()];
                hints->family<S>(n,m,open).add(atk ? item.val.mate() : item.val.nomate());
            }
        }
        if (cost && !item.val.solved()) item.val.pn = std::min(Inf-1,item.val.pn+cost);
        if constexpr (!atk) {
            if (!restricted && item.val.mate() && item.move.is_drop() &&
                (item.val.best & 127)==item.move.to()) {
                // A checking recapture that wins without using the captured
                // piece covers all other drops here, never a moving block.
                int src = (item.val.best>>7)&127;
                assert(src<81);
                Move take(src,item.move.to(),b.at(src),0,item.val.best & 16384);
                auto common = probe(position_key(b.key_after(Attack,take),Defend),h,ply+1);
                if (common.mate()) {
                    for (int j=choice+1; j<n; ++j) {
                        Move drop = items[j].move;
                        if (!drop.is_drop() || drop.to()!=take.to() || items[j].val.mate()) continue;
                        auto win = Value::win(common.hand,common.len+1,take.code);
                        items[j].val = win;
                        save(position_key(b.key_after(Defend,drop),Attack),win,ply+1,1);
                    }
                }
            }
        }
        if (atk ? item.val.mate() : item.val.nomate()) {
            r = one_child<S,irregular>(b,item,ply);
            break;
        }
    }
done:
    if constexpr ((tactical || main) && atk)
        if (context && r.mate()) hints->put(context,r.best,tactical);
    if (restricted) {
        mark_exclusion(b,S,h,r);
        if (r.independent_loss()) key ^= history.salt;
        else if (r.mate() && transfer_prefix_wins()) {
            if (r.hi || history.prefix_board(key)) {
                r.hand = h;
                r.hi = 1;
            }
        } else if (!history.prefix_probe() || r.mate()) r.hand = h;
        if (r.mate()) dependency(*this,r,key,h);
    }
    path.pop(ply);
    if (split && !r.solved()) key = estimate_key(key,r.hand);
    save(key,r,ply,budget.stats.nodes-begin);
    return r;
}
