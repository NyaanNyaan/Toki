#pragma once

#include "board.hpp"
#include <atomic>
#include <chrono>
#include <functional>
#include <memory>
#include <optional>
#include <vector>

namespace tsume {
constexpr int MaxPly = 4096;
constexpr int MaxHashMiB = 2048;

enum class Status { Mate, NoMate, Unknown };
// Thematic also permits a different piece to capture an interposition.
// Legal counts every physical reply, even a futile one.
enum class Rules { Tsume, Legal, Thematic };
enum class ProofLine { Longest, Guide };
struct Limits {
    std::uint64_t nodes = 0; // internal trial budgets
    std::int64_t millis = 0;
    const std::atomic_bool* stop = nullptr;
};
struct Stats {
    std::uint64_t nodes = 0, bounded = 0, return_tests = 0, return_cuts = 0;
    int depth = 0;
    double ms = 0;
};

struct Result {
    std::vector<Move> pv;
    int length = -1;
    bool surplus = false;
};
enum class Verdict { Complete, Incomplete, Unknown };
enum class Finding {
    Illegal, Repetition, NotTerminal, NoMate, Surplus, FutileDrop,
    LongerDefense, Escape, BetterAttack, Alternative, LastMove, PromotionChoice, PlacementChoice,
    Detour, Reordering, DefenseChoice, FutileBoardBlock, ThematicPlacement,
    MoveChoice, LongerNonpromotion, Restoration, TwoLonger, OtherCapture, SymmetricChoice
};

struct Progress {
    // Sampled search depth is independent of the move being verified.
    int depth = 0, max_depth = 0, root_depth = 0;
    std::uint32_t root_min = 0; // min(pn,dn) at the root or after its forced moves
    const char* phase = "search";
    int ply = 0;
    Move main{}, branch{};
    // While certifying a lower bound the current claim can be many
    // plies earlier than the move under verification. Zero outside it.
    int bound_ply = 0, bound_score = 0;
    Move bound_main{}, bound_trial{};
};

struct VerifyOptions {
    bool thematic = false;
    bool optimal_only = false;
    bool explain = true;
    bool find_line = false;
    bool ignore_retraces = false;
    bool all_attacks = false;
    int dual_limit = 0;
    bool brief = false;
    std::uint64_t joint_after = 8'000'000;
};
struct Notice {
    Finding kind;
    int ply; // one-based, terminal findings use the last ply
    Move move{};
    int length = -1; // alternative's remaining plies, including move if known
    std::vector<Move> continuation;
    // Material at the end of the alternative, when its score is known.
    std::optional<bool> surplus{};
    // For a detour or reordering, continuation ends just before rejoin_to.
    // All tied optimal continuations were checked, stopping each one at
    // its first qualifying rejoin. Show one shortest witness.
    int rejoin_to = 0;
    std::uint64_t rejoin_paths = 0;
    int longest_rejoin = 0;
    // Paired with continuation, including both initial moves. A tie
    // may end in a common final check with different pieces left on
    // the board. In that case there is no transposition to report.
    std::vector<Move> main_line{};
    // A detour may require an independent set of restoration proofs.
    // These counts never contribute to the main line's exemptions.
    int branch_retrace_groups = -1;
    int branch_retrace_loops = 0;
    bool common_finish = false;
    int dual_ply = 0;
    Move dual{};
    bool example = false; // the continuation is a witness, not an exact score
};
struct Verification {
    Verdict verdict = Verdict::Unknown;
    std::vector<Move> line;
    std::vector<Notice> findings;
    std::string reason;
    int checked = 0; // fully examined suffix plies (including duals in all_attacks)
    int duals = 0; // on the selected line only, never across tied lines
    bool surplus = false;
    struct RetraceLoop {
        int ply; // counts from the supplied start, including the variation
        Move drop, capture;
        Board virtual_position;
        std::vector<Move> line; // from the virtual take back to this checked position
        std::vector<Move> via;  // real moves from the first deviation to ply-1
        Board checked_position() const {
            auto b = virtual_position;
            b.reclaim(drop.before);
            b.undo(Attack,capture);
            b.undo(Defend,drop);
            return b;
        }
    };
    std::vector<RetraceLoop> retrace_loops;
};

struct Options {
    int hash = 128;
    bool optimal = true;
    int limit = 17;
    bool complete = false, thematic = false, historical = false;
    int dual_limit = 0;
};
struct Analysis {
    Status status = Status::Unknown;
    Result line;
    Move escape{};
    bool exact = false;
    bool ties_checked = false;
    bool partial_duals = false; // unavoidable dual established, list not exhaustive
    bool limited = false;
    int first_unproved = 0;
    std::string stopped;
    Stats stats;
    Verification check;
    std::vector<Notice> accepted;
    struct Finish { Move move; bool surplus; bool symmetric; };
    std::optional<std::vector<Finish>> finishes;
    struct Change { int ply, rejoin, before, after; };
    std::vector<Change> changes;
};
enum class Phase { Solving, Optimizing, Historical, Verifying, Finishing };
using Reporter = std::function<void(Phase, const Stats&, const Progress&, std::span<const Move>, const Analysis&)>;

class Solver {
public:
    struct Checks;
    using Previous = std::shared_ptr<const Checks>;
    explicit Solver(int hash_mib);
    ~Solver();
    Analysis run(const Board&, Side, std::span<const Board>, const Options&, Limits, const Reporter&,
                 Previous* = nullptr);
private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};
}  // namespace tsume
