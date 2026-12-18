#include "engine.hpp"

namespace tsume {
using namespace search;

namespace {
// Check across exactly one empty square. Prefer keeping the new
// checker closer to the centre if several such drops are possible.
Move one_gap(const Board& b) {
    MoveList list;
    b.generate(Attack,list);
    Move best{};
    const int middle = square(4,4);
    for (Move m : list) {
        if (!m.is_drop() || (m.before!=Lance && m.before!=Bishop && m.before!=Rook) ||
            distance(m.to(),b.king[Defend])!=2) continue;
        if (!best || distance(m.to(),middle)<distance(best.to(),middle)) best = m;
    }
    return best;
}
}

// A recapture by the king can enable a checking capture of a major
// piece. On a bare board, try drawing the king far enough away from
// the edge to leave room for an interposition. In that case ask for
// a quick proof against every other flight before following the king.
std::vector<Move> Solver::Impl::lure(const Board& b) {
    const bool bare = count(b.occupied)==1;
    if (bare && one_gap(b)) return {};
    MoveList checks;
    b.generate(Attack,checks);
    int best = -1;
    std::vector<Move> line;
    for (Move a : checks) {
        if (!a.is_drop() || a.before>=Bishop || distance(a.to(),b.king[Defend])!=1) continue;
        Board c = b;
        c.play(Attack,a);
        MoveList replies;
        c.generate(Defend,replies);
        Move d = replies.find(Move(b.king[Defend],a.to(),King,a.before).code);
        if (!d) continue;
        Board q = c;
        q.play(Defend,d);
        if (bare) {
            Move check = one_gap(q);
            if (!check || replies.size<=best) continue;
            bool forced = true;
            for (Move f : replies) {
                if (f==d) continue;
                Board other = c;
                other.play(Defend,f);
                weigh_flights = true;
                if (!scout(other,Attack,0,Strategy::Tactical,32'768,Inf).mate()) {
                    forced = false;
                    break;
                }
            }
            if (forced) {
                best = replies.size;
                line = {a,d,check};
            }
        } else {
            MoveList next;
            q.generate(Attack,next);
            for (Move x : next) {
                if (raw(x.capture)<Bishop || raw(x.before)>=Bishop) continue;
                // First maximise the captured piece, then prefer a
                // cheaper sacrifice and recapture.
                int score = 32*raw(x.capture)-4*a.before-x.before+x.promotes();
                if (score>best) {
                    best = score;
                    line = {a,d,x};
                }
            }
        }
    }
    return line;
}

// The child follows a bishop drop with one intervening square.
// All moves here are ordering suggestions. Build even a partial chase
// out of legal moves, stopping at the last proposed check.
std::vector<Move> search::drive_king(const Board& child, Move bishop, Move response) {
    std::vector<Move> line;
    Board b = child;
    auto play = [&](Move request) {
        Side side = Side(line.size()&1);
        MoveList moves;
        b.generate(side,moves);
        Move m = moves.find(request.code);
        if (!m) return false;
        line.push_back(m);
        b.play(side,m);
        return true;
    };
    auto pawn = [&] {
        int k = b.king[Defend];
        return rank(k)<8 && play(Move::drop(Pawn,k+9));
    };

    int king = b.king[Defend];
    bool exchange = response.before==Bishop;
    if (exchange) {
        // If a bishop interposes, exchange it and repeat the check
        // from the other diagonal. Try the same defence again.
        if (!play(Move(bishop.to(),response.to(),Bishop,Bishop,true)) ||
            !play(Move(king,response.to(),King,Horse))) return {};
        king = b.king[Defend];
        bishop = one_gap(b);
        if (bishop.before!=Bishop || !play(bishop) ||
            !play(Move::drop(Bishop,(bishop.to()+king)/2))) return {};
    }
    int dx = file(bishop.to())<file(king) ? 1 : -1;
    if (!exchange) {
        // Against a minor piece, or after a flight along the back
        // rank away from the bishop, draw the king out with a gold.
        // Probe pawn and rook interpositions directly.
        bool away = response.before==King && rank(king)==0 &&
                    std::abs(file(king)-file(bishop.to()))>2;
        if (!away && !(response.before>=Lance && response.before<=Gold)) return {};
        if (unsigned(file(king)+dx)>=9 || rank(king)>=8) return {};
        int to = king+9+dx;
        if (!play(Move::drop(Gold,to))) return {};
        if (!play(Move(king,to,King,Gold))) return line;
    }

    // Drive the king away from the bishop. After the exchange follow
    // it to the corner, then let it take pawns on the way back out.
    if (pawn()) {
        while (true) {
            int from = b.king[Defend], x = file(from)+dx;
            if (unsigned(x)>=9 || (!exchange && (x==0 || x==8))) break;
            if (!play(Move(from,from+dx,King,0)) || !pawn()) break;
        }
    }
    while (exchange && (line.size()&1) && rank(b.king[Defend])<=2) {
        int from = b.king[Defend];
        int to = from+9;
        if (file(from)==0 || file(from)==8) to -= dx;
        if (unsigned(to)>=81 || b.cell[to]!=piece(Attack,Pawn) ||
            !play(Move(from,to,King,Pawn)) || !pawn()) break;
    }
    if (!(line.size()&1)) line.pop_back();
    return line;
}

std::optional<Value> Solver::Impl::follow(const Board& root, std::span<const Move> hint) {
    Board pos = root;
    std::vector<Board> path;
    path.reserve(hint.size()+1);
    path.push_back(pos);
    for (Move request : hint) {
        budget.visit(0);
        Side side = Side((path.size()-1)&1);
        MoveList legal;
        pos.generate(side,legal);
        Move m = legal.find(request.code);
        if (!m) throw std::invalid_argument("illegal hint at ply "+std::to_string(path.size()));
        pos.play(side,m);
        path.push_back(pos);
    }
    for (int i=int(path.size())-1; i>=0; --i) {
        auto v = separate(path[i],Side(i&1));
        if (!i) return v;
        if (v.nomate()) break;
    }
    return {};
}

// Each interposition changes both reserves and the geometry of the
// chase. Do not let one large subtree dictate move order in the next.
// Keep a bounded working set per reply and carry over only proven wins.
std::optional<Value> Solver::Impl::bishop_check(const Board& root, Move check) {
    Board b = root;
    b.play(Attack,check);
    MoveList replies;
    b.generate(Defend,replies);
    std::vector<std::pair<Key,Value>> wins;
    auto retained = std::make_unique<Archive>();
    retained->enabled = archive.enabled;
    constexpr std::size_t working = (64u<<20)/sizeof(Bucket);
    for (Move d : replies) {
        Board child = b;
        child.play(Defend,d);
        table.reset_to(std::min(working,table.maximum));
        budget.origin.nodes = budget.stats.nodes;
        patterns.start(child);
        archive.clear_records();
        auto v = follow(child,drive_king(child,check,d));
        if (!v) v = separate(child,Attack);
        if (!v->mate()) return {};
        if (archive.enabled) retain_strategy(child,*v,*retained);
        wins.emplace_back(position_key(child.key,Attack),*v);
    }
    table.reset();
    budget.origin.nodes = budget.stats.nodes;
    if (archive.enabled) archive = std::move(*retained);
    patterns.start(root);
    for (auto [key,v] : wins) save(key,v,0,1'000'000);
    if (!separate(b,Defend).mate()) return {};
    return separate(root,Attack);
}

std::optional<Value> Solver::Impl::opening(const Board& root) {
    const bool mirror = file(root.king[Defend])>4;
    Board pos = mirror ? root.mirrored() : root;
    const bool bare = count(pos.occupied)==1;
    Move bishop{};
    std::vector<Move> proposed;
    if (bare) {
        if (!(pos.hand[Attack] & (field(Lance)|field(Bishop)|field(Rook)))) return {};
        bishop = one_gap(pos);
        if (bishop && (bishop.before!=Bishop || rank(pos.king[Defend])!=0 ||
                       !number(pos.hand[Attack],Gold) || number(pos.hand[Attack],Pawn)<2))
            return {};
    } else {
        if (!(pos.pieces[Defend][Bishop] | pos.pieces[Defend][Rook])) return {};
        proposed = lure(pos);
        if (proposed.empty()) return {};
    }

    // Keep short ordinary searches unchanged, including disproofs.
    weigh_flights = bool(root.side[Attack]);
    auto first = scout(root,Attack,0,Strategy::Tactical,2'000'000,Inf);
    if (first.solved()) {
        if (first.nomate()) set_strategy(Strategy::Tactical);
        return first;
    }

    std::optional<Value> proof;
    if (bishop) {
        try_nodes(400'000'000,[&] { proof = bishop_check(pos,bishop); });
        if (!proof) {
            table.reset();
            budget.origin.nodes = budget.stats.nodes;
            archive.clear_records();
            patterns.start(root);
        }
    } else {
        if (bare) proposed = lure(pos);
        if (proposed.empty()) return {};
        table.reset();
        budget.origin.nodes = budget.stats.nodes;
        archive.clear_records();
        patterns.start(pos);
        try_nodes(320'000'000,[&] { proof = follow(pos,proposed); });
    }
    if (mirror) patterns.start(root);
    if (proof) {
        archive.mirrored = mirror;
        if (proof->nomate()) set_strategy(Strategy::Tactical);
    }
    return proof;
}
}  // namespace tsume
