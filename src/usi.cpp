#include "solver.hpp"
#include <charconv>
#include <condition_variable>
#include <exception>
#include <functional>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string_view>
#include <system_error>
#include <utility>
#ifdef _WIN32
#include <thread>
#else
#include <pthread.h>
#endif
#ifdef TOKI_CP932
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#endif

namespace {
using namespace tsume;
using std::string;
using std::to_string;
using Line = std::span<const Move>;

constexpr char Initial[] = "lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b - 1";

struct Position {
    Board board;
    Side turn = Attack;
    std::vector<Board> prefix;

    explicit Position(std::istream& in) {
        string kind, rows, color, hand, ply;
        in >> kind;
        if (kind=="startpos") board = Board::parse(Initial);
        else if (kind=="sfen" && in >> rows >> color >> hand >> ply) {
            board = Board::parse(rows+" "+color+" "+hand+" "+ply);
            turn = color=="b" ? Attack : Defend;
        } else throw std::invalid_argument("SFEN または startpos を指定してください。");
        board.validate(turn,false);
        string token;
        if (in >> token) {
            if (token!="moves") throw std::invalid_argument("手順の前に moves が必要です。");
            while (in >> token) {
                Move m = board.parse_move(turn,token);
                Board next = board;
                next.play(turn,m);
                if (turn==Attack ? next.checkers(Defend)!=0 : board.checkers(Defend)!=0) {
                    if (prefix.size()>=MaxPly-1) throw std::invalid_argument("連続王手の履歴が長すぎます。");
                    prefix.push_back(board);
                } else prefix.clear();
                board = next;
                turn = other(turn);
            }
        }
        board.search_ply = 0; // position ... moves ... precedes this search
    }
};

int integer(const string& text) {
    int n;
    auto last = text.data()+text.size();
    auto [end,err] = std::from_chars(text.data(),last,n);
    if (err!=std::errc() || end!=last || n<0) throw std::invalid_argument("整数の指定が正しくありません。");
    return n;
}

void option(Options& opt, std::istream& in) {
    string name, key, value, arg;
    if (!(in >> name >> key >> value >> arg) || name!="name" || value!="value") return;
    auto flag = [&] {
        if (arg=="true" || arg=="1" || arg=="on") return true;
        if (arg=="false" || arg=="0" || arg=="off") return false;
        throw std::invalid_argument(key+" は true または false で指定してください。");
    };
    if (key=="USI_Hash" || key=="USI_HASH") opt.hash = std::clamp(integer(arg),64,MaxHashMiB);
    if (key=="OPTIMAL_LIMIT") opt.limit = std::clamp(integer(arg),1,MaxPly-1);
    if (key=="OPTIMAL_MODE") opt.optimal = flag();
    if (key=="COMPLETE_MODE") opt.complete = flag();
    if (key=="DUAL_LIMIT") opt.dual_limit = std::min(integer(arg),9999);
    if (key=="THEMATIC_MODE") opt.thematic = flag();
    if (key=="HISTORICAL_MODE") opt.historical = flag();
}

struct Request {
    bool mate = false, hold = false;
    std::int64_t millis = 0;

    explicit Request(std::istream& in) {
        string token;
        in >> token;
        hold = token=="infinite";
        mate = token=="mate";
        if (mate && in >> token && token!="infinite") {
            millis = std::max(1,integer(token));
        }
    }
};

string usi(Line moves) {
    string s;
    for (Move m : moves) s += " "+m.usi();
    return s;
}

string japanese(Side side, Move m, const Board* position = nullptr) {
    static constexpr const char* files[] = {"１","２","３","４","５","６","７","８","９"};
    static constexpr const char* ranks[] = {"一","二","三","四","五","六","七","八","九"};
    static constexpr const char* pieces[] = {"","歩","香","桂","銀","金","角","飛","玉",
                                              "と","成香","成桂","成銀","","馬","龍"};
    if (!m) return "";
    string s = side==Attack ? "▲" : "△";
    s += files[file(m.to())];
    s += ranks[rank(m.to())];
    s += pieces[m.before];
    if (m.is_drop()) s += side==Defend ? "合" : "打";
    else if (m.promotes()) s += "成";
    else if (promotable(m.before) && (table::zone[side] & (bit(m.from())|bit(m.to())))) s += "不成";
    // In KIF the source square can distinguish two pieces with the
    // same name, e.g. the two rooks in a symmetric pair of checks.
    if (position && !m.is_drop()) {
        auto others = position->attackers(m.to(),side) & ~bit(m.from());
        while (others) {
            if (position->at(pop(others))!=m.before) continue;
            s += "("+to_string(file(m.from())+1)+to_string(rank(m.from())+1)+")";
            break;
        }
    }
    return s;
}

string kifu(Board b, Side side, Line moves) {
    string s;
    for (Move m : moves) {
        s += " "+japanese(side,m,&b);
        b.play(side,m);
        side = other(side);
    }
    return s;
}

const char* name(Finding f) {
    switch (f) {
        case Finding::Alternative: return "余詰";
        case Finding::Surplus: return "駒余り";
        case Finding::PromotionChoice: return "成生非限定";
        case Finding::PlacementChoice: return "打場所非限定";
        case Finding::SymmetricChoice: return "左右対称着手";
        case Finding::LastMove: return "最終手余詰";
        case Finding::DefenseChoice: return "変同";
        case Finding::ThematicPlacement: return "趣向作の打場所非限定";
        case Finding::Detour: return "迂回手順";
        case Finding::Reordering: return "手順前後";
        case Finding::MoveChoice: return "着手非限定";
        case Finding::LongerNonpromotion: return "嫌がらせ不成";
        case Finding::Restoration: return "復元型無駄合";
        case Finding::TwoLonger: return "２手変長";
        case Finding::OtherCapture: return "王手した駒と別の駒で取る無駄合";
        case Finding::FutileBoardBlock: return "移動合による無駄合";
        case Finding::FutileDrop: return "無駄合";
        case Finding::Repetition: return "連続王手の千日手";
        case Finding::Escape: return "逃れ";
        case Finding::LongerDefense: return "変化長手数";
        case Finding::BetterAttack: return "早詰";
        case Finding::NotTerminal: return "未収束";
        case Finding::Illegal: return "非合法手";
        case Finding::NoMate: return "不詰";
    }
    return "";
}

string notice(const Notice& n, Side first, Line line, const Board& before) {
    string s = name(n.kind);
    if (n.kind==Finding::OtherCapture) {
        s += n.ply>int(line.size()) ? "　詰上がりで " : "　"+to_string(n.ply)+"手目 ";
        Board after = before;
        after.play(Defend,n.move);
        return s+japanese(Defend,n.move,&before)+" "+japanese(Attack,n.continuation.front(),&after)+
               "。趣向作のルールで許容";
    }
    if (n.ply<=0 || n.ply>int(line.size())) return s;
    Side turn = n.ply%2 ? first : other(first);
    s += "　"+to_string(n.ply)+"手目 ";
    if (n.kind==Finding::DefenseChoice) {
        s += japanese(Defend,n.move,&before);
        if (n.dual)
            s += "　希望限定。この応手には"+to_string(n.dual_ply)+"手目 "+japanese(Attack,n.dual)+" の余詰あり";
        return s;
    }
    if (n.kind==Finding::SymmetricChoice)
        return s+japanese(turn,n.move.mirrored(),&before)+" ／ "+japanese(turn,n.move,&before);
    s += japanese(turn,line[n.ply-1],&before);
    if (n.move && n.move!=line[n.ply-1]) s += " ／ "+japanese(turn,n.move,&before);
    if (n.kind==Finding::TwoLonger)
        s += " 以下は残り"+to_string(n.length)+"手（全"+to_string(n.ply-1+n.length)+
             "手）で駒余り。歴史的ルールで許容";
    else if (n.kind==Finding::Restoration)
        s += " は歴史的ルールで無駄合";
    else if (!n.example && n.length>0 && n.kind!=Finding::LastMove) {
        s += " 以下"+to_string(n.length)+"手";
        if (n.surplus) s += *n.surplus ? "駒余り" : "駒余らず";
    }
    if (n.rejoin_to>0) s += "。"+to_string(n.rejoin_to-1)+"手目直後に合流";
    if (n.rejoin_paths>1) s += "（最善"+to_string(n.rejoin_paths)+"通りを照合）";
    if (n.kind==Finding::ThematicPlacement || n.kind==Finding::MoveChoice ||
        n.kind==Finding::LongerNonpromotion || n.kind==Finding::Detour || n.kind==Finding::Reordering)
        s += "。趣向作のルールで許容";
    if (n.continuation.size()>1)
        s += (n.example ? "　手順例" : "　別順")+kifu(before,turn,n.continuation);
    return s;
}

// Long mates need more stack than the default worker on macOS or musl.
// Match the 32 MiB reserved by the Windows linker in CMakeLists.txt.
class SearchThread {
#ifdef _WIN32
    std::thread thread;
public:
    bool joinable() const { return thread.joinable(); }
    void join() { thread.join(); }
    void start(std::function<void()> task) { thread = std::thread(std::move(task)); }
#else
    pthread_t thread{};
    std::function<void()> job;
public:
    bool joinable() const { return bool(job); }
    void join() {
        if (pthread_join(thread,nullptr)) std::terminate();
        job = {};
    }
    void start(std::function<void()> task) {
        job = std::move(task);
        pthread_attr_t attr;
        int err = pthread_attr_init(&attr);
        if (!err) {
            err = pthread_attr_setstacksize(&attr,32u*1024*1024);
            if (!err) err = pthread_create(&thread,&attr,[](void* context) -> void* {
                static_cast<SearchThread*>(context)->job();
                return nullptr;
            },this);
            pthread_attr_destroy(&attr);
        }
        if (err) {
            job = {};
            throw std::system_error(err,std::generic_category());
        }
    }
#endif
};

// All protocol output goes through one writer, even during a long
// analysis. Commands such as stop and quit are handled on the GUI thread.
class Engine {
    const bool metrics;
    Options opt;
    std::optional<Position> position;
    Solver::Previous previous;
    SearchThread worker;
    std::atomic_bool stop = false;
    std::mutex mutex;
    std::condition_variable changed;
    bool silent = false, hold = false;

    void send(const string& s) {
        std::lock_guard guard(mutex);
        if (!silent) std::cout << s << '\n' << std::flush;
    }
    void comment(const string& s) {
#ifdef TOKI_CP932
        // Protocol tokens stay ASCII. Only the free-text part needs conversion.
        std::wstring wide(s.size(),L' ');
        int n = MultiByteToWideChar(CP_UTF8,0,s.data(),int(s.size()),wide.data(),int(wide.size()));
        string bytes(2*n,' ');
        int len = WideCharToMultiByte(932,0,wide.data(),n,bytes.data(),int(bytes.size()),nullptr,nullptr);
        if (len>0) { send("info string "+bytes.substr(0,len)); return; }
#endif
        send("info string "+s);
    }
    void release() {
        std::lock_guard guard(mutex);
        hold = false;
        changed.notify_all();
    }
    void finish(bool discard) {
        if (!worker.joinable()) return;
        {
            std::lock_guard guard(mutex);
            silent = discard;
            hold = false;
            stop.store(true,std::memory_order_relaxed);
        }
        changed.notify_all();
        worker.join();
        silent = false;
    }
    void info(const Stats& stats, Side turn, Line line, const Analysis& a,
              const Progress* progress = nullptr) {
        std::ostringstream out;
        const auto ms = std::max<std::int64_t>(1,std::int64_t(stats.ms));
        out << "info";
        // USI pairs time with a PV. The benchmark also times empty results.
        if (!line.empty() || metrics) out << " time " << ms;
        out << " nodes " << stats.nodes << " nps " << stats.nodes*1000/ms;
        if (a.status==Status::Mate) {
            if (progress && !line.empty())
                out << " depth " << progress->root_depth << " seldepth " << line.size();
            else out << " depth " << line.size();
            out << " score mate ";
            if (a.exact) out << (turn==Attack ? 1 : -1)*int(line.size());
            else out << (turn==Attack ? "+" : "-");
        } else if (progress) {
            out << " depth " << progress->depth << " seldepth " << progress->max_depth;
            // Use the GUI's score column for search effort until a mate is proven.
            if (progress->root_min) out << " score cp " << progress->root_min;
        }
        if (!line.empty()) out << " pv" << usi(line);
        send(out.str());
    }
    void results(const Analysis& a, const Options& options, const Position& start) {
        const Side side = start.turn;
        const auto& pv = a.line.pv;
        if (a.status==Status::Mate) {
            info(a.stats,side,pv,a);
            for (const auto& change : a.changes) {
                if (change.before==change.after) {
                    comment(to_string(change.ply)+"手目の指し手を、同手数で駒が余る順に変更しました。");
                    continue;
                }
                string s = to_string(change.ply)+"手目に短縮を発見。";
                if (change.rejoin) s += "変更前の"+to_string(change.rejoin)+"手目直後に合流し、";
                comment(s+to_string(change.before)+"手から"+to_string(change.after)+"手に更新しました。");
            }
            if (pv.empty()) comment("すでに詰んでいます。");
            else {
                string title = side==Attack ? "詰み" : "詰まされ";
                if (a.exact) title += "（最善手順）";
                else if (a.limited) title += "（擬最善）";
                else title += "（手順例）";
                comment(title+"　"+to_string(pv.size())+"手、"+(a.line.surplus ? "駒余り" : "駒余らず"));
            }
            if (a.limited) {
                comment(to_string(a.first_unproved)+"手目の比較が未証明です。この手順は擬最善です。");
                comment("擬最善では、最善手順と手数や駒余りが異なることがあります。"
                        "最善性を証明するには OPTIMAL_LIMIT の上限を上げてください。");
            }
            auto findings = a.accepted;
            if (a.check.verdict!=Verdict::Unknown)
                findings.insert(findings.end(),a.check.findings.begin(),a.check.findings.end());
            std::stable_sort(findings.begin(),findings.end(),
                             [](const Notice& x,const Notice& y) { return x.ply<y.ply; });
            // Advance along the sorted findings once. A variation starts
            // on the board just before the announced move.
            Board before = start.board;
            int played = 0;
            auto advance = [&](int ply) {
                while (played+1<ply && played<int(pv.size())) {
                    before.play(played%2 ? other(side) : side,pv[played]);
                    ++played;
                }
            };
            for (std::size_t i=0; i<findings.size(); ++i) {
                const auto& f = findings[i];
                if (a.finishes && f.ply==int(pv.size()) &&
                    (f.kind==Finding::LastMove || f.kind==Finding::Alternative ||
                     f.kind==Finding::SymmetricChoice)) continue;
                advance(f.ply);
                auto text = notice(f,side,pv,before);
                if (f.kind==Finding::DefenseChoice && !f.dual) {
                    while (i+1<findings.size()) {
                        const auto& next = findings[i+1];
                        if (next.kind!=f.kind || next.ply!=f.ply || next.dual) break;
                        text += "、"+japanese(Defend,next.move,&before);
                        ++i;
                    }
                }
                comment(text);
            }
            if (a.exact && pv.size()>1 && !a.ties_checked)
                comment("変同の確認は完了していません。");
            if (a.finishes) {
                if (a.finishes->empty()) comment("最終手余詰なし");
                else {
                    if (a.line.surplus && a.partial_duals) comment("最終手余詰あり");
                    else comment("最終手余詰あり（"+to_string(a.finishes->size())+"通り）");
                    if (played==int(pv.size())) before.undo(Attack,pv.back());
                    else advance(int(pv.size()));
                    for (const auto& alt : *a.finishes) {
                        if (alt.symmetric) {
                            comment(notice({Finding::SymmetricChoice,int(pv.size()),alt.move,1,{}},side,pv,before));
                            continue;
                        }
                        string s = japanese(Attack,alt.move,&before)+(alt.surplus ? " は１手駒余り" : " は１手駒余らず");
                        if (options.optimal || options.complete)
                            s += alt.surplus ? "の余詰" : "のため許容";
                        comment(s);
                    }
                }
            } else if (!pv.empty()) comment("最終手余詰は未確認です。");
        } else if (a.status==Status::NoMate) {
            if (a.escape) {
                info(a.stats,side,Line(&a.escape,1),a);
                comment("不詰。逃れの手は "+japanese(side,a.escape,&start.board)+" です。");
            } else {
                info(a.stats,side,{},a);
                comment(a.check.findings.empty() ? "不詰です。" : "先行局面に戻るため不詰です。");
            }
        } else info(a.stats,side,{},a);
        if (!a.stopped.empty()) {
            string reason = a.stopped=="stop" ? "探索を中断しました。" :
                            a.stopped=="time" ? "指定時間に達しました。" :
                            a.stopped=="depth" ? "探索の深さが内部上限に達しました。" :
                            a.stopped=="memory" ? "探索用のメモリを確保できませんでした。" :
                            a.stopped=="proof size" ? "詰不詰の証明手順が記録容量を超えました。" :
                            "探索を続けられませんでした（"+a.stopped+"）。";
            if (a.status==Status::Unknown) reason += "詰不詰は未確定です。";
            else if (!a.exact && (options.optimal || options.complete)) reason += "最善性は未確定です。";
            comment(reason);
        }
        if (options.complete) {
            if (a.partial_duals && a.check.verdict==Verdict::Incomplete) {
                if (options.dual_limit && a.stopped.empty())
                    comment("余詰を指定の"+to_string(options.dual_limit)+"件確認したため、検査を終了しました。");
                else comment("余詰の列挙は完了していません。");
            }
            if (a.check.verdict==Verdict::Complete) comment("完全性検査の結果は完全作です。");
            else if (a.check.verdict==Verdict::Incomplete) comment("完全性検査の結果は不完全作です。");
            else comment("完全性は未確定です。");
        }
    }

    void search(const Position& p, const Options& options, const Request& req) {
        string last = req.mate ? "checkmate timeout" : "bestmove resign";
        try {
            if (p.turn==Defend && !p.board.checkers(Defend)) {
                comment("後手玉は王手されていません。すでに逃れています。");
                if (req.mate) last = "checkmate nomate";
            } else {
                string message = p.turn==Attack ? "先手の詰みを探索します。" : "後手の逃れを探索します。";
                if (options.complete) message += "完全性も検査します。";
                if (options.thematic && (options.optimal || options.complete))
                    message += "趣向作のルールを適用します。";
                if (options.historical && (options.optimal || options.complete))
                    message += "歴史的ルールを適用します。";
                comment(message);
                if (!p.prefix.empty())
                    comment("直前の連続王手の履歴を引き継ぎ、先行局面に戻る手順を除外します。");
                comment("詰不詰を探索中");
                bool announced = false;
                auto announce = [&](const Analysis& a) {
                    if (announced || a.status!=Status::Mate || a.line.pv.empty()) return;
                    announced = true;
                    comment("******** 詰みを発見しました ********");
                    if (options.optimal || options.complete) comment("最善手順を探索中");
                };
                bool dual_announced = false;
                bool line_announced = false;
                auto announce_line = [&](const Analysis& a) {
                    if (line_announced || (!announced && !options.complete) ||
                        (!options.optimal && !options.complete) ||
                        a.status!=Status::Mate || (!a.exact && !a.limited)) return;
                    line_announced = true;
                    comment(a.exact ? "******** 最善手順が確定しました ********"
                                    : "******** 擬最善手順が確定しました ********");
                    if (options.complete) comment("完全性を判定中");
                };
                int last_ply = 0;
                Move last_move{};
                auto update = [&](Phase phase, const Stats& stats, const Progress& progress, Line line,
                                  const Analysis& a) {
                    announce(a);
                    if (!line_announced && (phase==Phase::Verifying || phase==Phase::Finishing)) {
                        announce_line(a);
                        last_ply = 0;
                    }
                    if (phase==Phase::Verifying && options.dual_limit!=1 &&
                        a.partial_duals && a.check.verdict==Verdict::Incomplete && !dual_announced) {
                        dual_announced = true;
                        comment("どの最善手順にも余詰があります。引き続き余詰を列挙します。");
                    }
                    const bool bound = progress.bound_ply!=0;
                    int ply = bound ? progress.bound_ply : progress.ply;
                    if (phase!=Phase::Solving && ply>0 && ply<=int(line.size())) {
                        Move move = bound ? progress.bound_trial : progress.branch;
                        if (!move) move = bound ? progress.bound_main : progress.main;
                        if (!move) move = line[ply-1];
                        if (ply!=last_ply || move!=last_move || move.before!=last_move.before) {
                            Side turn = ply%2 ? p.turn : other(p.turn);
                            Board before = p.board;
                            for (int i=0; i<ply-1; ++i)
                                before.play(i%2 ? other(p.turn) : p.turn,line[i]);
                            comment(to_string(ply)+"手目の変化 "+japanese(turn,move,&before)+" を検討中");
                            last_ply = ply;
                            last_move = move;
                        }
                    }
                    info(stats,p.turn,line,a,&progress);
                };
                Solver solver(options.hash);
                if (options.complete) previous.reset();
                auto a = solver.run(p.board,p.turn,p.prefix,options,{0,req.millis,&stop},update,&previous);
                // A proof-only search can finish before the first periodic update.
                announce(a);
                announce_line(a);
                results(a,options,p);
                if (req.mate) {
                    if (a.status==Status::Mate) last = "checkmate"+usi(a.line.pv);
                    else if (a.status==Status::NoMate)
                        last = "checkmate nomate";
                }
            }
        } catch (const std::exception& ex) {
            comment(string("探索エラー　")+ex.what());
        } catch (...) {
            comment("探索を完了できませんでした。");
        }
        std::unique_lock lock(mutex);
        changed.wait(lock,[&]{ return !hold; });
        if (!silent) std::cout << last << '\n' << std::flush;
    }
public:
    explicit Engine(bool metrics) : metrics(metrics) {}
    ~Engine() { finish(true); }
    void loop() {
        string line;
        while (std::getline(std::cin,line)) {
            std::istringstream in(line);
            string command;
            if (!(in >> command)) continue;
            bool mate = true;
            try {
                if (command=="usi") {
                    send("id name Toki\nid author Toki Onjoji\n"
                         "option name USI_Hash type spin default 128 min 64 max 2048\n"
                         "option name OPTIMAL_MODE type check default true\n"
                         "option name OPTIMAL_LIMIT type spin default 17 min 1 max 4095\n"
                         "option name COMPLETE_MODE type check default false\n"
                         "option name DUAL_LIMIT type spin default 0 min 0 max 9999\n"
                         "option name THEMATIC_MODE type check default false\n"
                         "option name HISTORICAL_MODE type check default false\nusiok");
                } else if (command=="isready") send("readyok");
                else if (command=="setoption") option(opt,in);
                else if (command=="position") {
                    finish(true);
                    position.reset();
                    position.emplace(in);
                } else if (command=="go") {
                    finish(true);
                    Request req(in);
                    mate = req.mate;
                    // Shogidokoro asks mate-only engines to resign in a
                    // regular game. Keep infinite analysis available to
                    // GUIs that show the comments and PV in that mode.
                    if (!req.mate && !req.hold) {
                        send("bestmove resign");
                        continue;
                    }
                    if (!position) {
                        comment("有効な局面がありません。position で局面を指定してください。");
                        send(req.mate ? "checkmate timeout" : "bestmove resign");
                        continue;
                    }
                    stop = false;
                    hold = req.hold;
                    worker.start([this,options=opt,req] { search(*position,options,req); });
                } else if (command=="stop") finish(false);
                else if (command=="usinewgame" || command=="gameover") {
                    finish(true);
                    position.reset();
                    previous.reset();
                } else if (command=="quit") return;
            } catch (const std::exception& e) {
                comment(string("入力エラー　")+e.what());
                if (command=="go") send(mate ? "checkmate timeout" : "bestmove resign");
            }
        }
        // A finite stream of commands can end just after "go mate".
        release();
        if (worker.joinable()) worker.join();
    }
};
}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Engine{argc==2 && std::string_view(argv[1])=="--stats"}.loop();
}
