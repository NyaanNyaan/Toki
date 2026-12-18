"""End-to-end checks against a running USI engine, using the standard library."""
from pathlib import Path
from queue import Queue, Empty
import re
import subprocess
import sys
import threading
import time


class Session:
    def __init__(self, metrics=False):
        command = [Path(sys.argv[1]).resolve()]
        if metrics:
            command.append("--stats")
        self.engine = subprocess.Popen(
            command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, encoding=sys.argv[2] if len(sys.argv) > 2 else "utf-8")
        self.lines = Queue()
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        for line in self.engine.stdout:
            self.lines.put(line.rstrip("\r\n"))
        self.lines.put(None)

    def send(self, text):
        print(text, file=self.engine.stdin, flush=True)

    def until(self, prefix, seconds=15):
        lines = []
        deadline = time.monotonic() + seconds
        while True:
            try:
                line = self.lines.get(timeout=max(0, deadline-time.monotonic()))
            except Empty:
                raise AssertionError(("no reply", prefix, lines[-4:])) from None
            assert line is not None, ("unexpected EOF", lines[-4:])
            lines.append(line)
            if line.startswith(prefix):
                return "\n".join(lines)

    def solve(self, fen, wanted=None, seconds=60):
        self.send("position sfen "+fen+"\ngo mate infinite")
        text = self.until("checkmate", seconds)
        assert "エラー" not in text and "未確定" not in text, text
        check_output(text)
        if wanted is not None:
            assert text.splitlines()[-1] == "checkmate"+(" "+wanted if wanted else ""), text
        return text

    def set(self, key, arg):
        self.send(f"setoption name {key} value {arg}")

    def close(self):
        if self.engine.poll() is None:
            self.send("quit")
            self.engine.wait(timeout=5)
        assert self.engine.returncode == 0


searching = "info string 詰不詰を探索中"
found = "info string ******** 詰みを発見しました ********"
optimizing = "info string 最善手順を探索中"


def check_stats(lines):
    ms = peak = 0
    nodes = -1
    for line in lines:
        if not line.startswith("info ") or line.startswith("info string "):
            continue
        header, _, moves = line.partition(" pv ")
        m = re.fullmatch(r"info(?: time (\d+))? nodes (\d+) nps (\d+)(.*)", header)
        assert m and bool(m[1]) == bool(moves) and int(m[2]) >= nodes, line
        nodes = int(m[2])
        if moves:
            assert int(m[1]) >= ms, line
            ms = int(m[1])
            assert ms > 0 and int(m[3]) == nodes*1000//ms, line
        n = len(moves.split())
        if "score mate" in header:
            # A variation can go beyond the end of the provisional line.
            depth = fr"\d+ seldepth {n}" if "seldepth" in header else str(n)
            assert re.fullmatch(fr" depth {depth} score mate (?:[+-]|-?{n})", m[4]), line
        elif "seldepth" in header:
            depth = re.fullmatch(r" depth (\d+) seldepth (\d+)(?: score cp ([1-9]\d*))?", m[4])
            assert depth and n <= int(depth[1]) <= int(depth[2]) and peak <= int(depth[2]), line
            peak = int(depth[2])
        else:  # No mate, or stopped before the proof.
            assert not m[4] and n <= 1, line
    assert nodes >= 0, lines


def tied_replies(text):
    ties = {}
    moves = text.splitlines()[-1].split()[1:]
    for ply, line in re.findall(r"^info string 変同　(\d+)手目 (.*)$", text, re.M):
        assert "（最善手順）" in text and "△" in line, text
        ply = int(ply)
        choices = ties.setdefault(ply, set())
        for move in re.findall(r"△[^（]+（([^）]+)）", line):
            assert move != moves[ply-1] and move not in choices, line
            choices.add(move)
    return ties


def check_output(text):
    lines = text.splitlines()
    check_stats(lines)
    tied_replies(text)
    assert lines.count(searching) == 1, text
    assert lines.count(optimizing) <= 1, text
    assert not any(word in text for word in (
        "変化の上限", "手目から", "詰否", "節点",
        "強制合流を検査中", "候補手", "初形の詰みを確認済み")), text
    assert not any(" nodes " in s or " nps " in s for s in lines if s.startswith("info string ")), text
    assert ("最善手順より短い" in text) == ("（擬最善）" in text), text
    # Filtering a futile block can turn an initial proof into a zero-ply mate.
    if lines[-1] in ("checkmate nomate", "checkmate timeout"):
        assert found not in lines and optimizing not in lines, text
    elif lines[-1] == "checkmate" and " pv " not in text:
        assert found not in lines and optimizing not in lines, text
    else:
        assert lines.count(found) == 1, text
        if optimizing in lines:
            assert lines.index(searching) < lines.index(found) < lines.index(optimizing), text


one = "8k/9/8P/9/9/9/9/9/9 b G 1"
two_finishes = "8k/9/7G1/9/9/9/9/9/9 b G 1"
rook_finishes = "8k/9/6NG1/9/9/9/9/9/9 b Rg 1"
escape = "8k/8R/9/9/9/9/9/9/9 w - 1"
silver = "6B2/6B1k/9/9/9/9/9/9/9 b S 1"
bishop = "8s/6s1k/5Np1B/5r2+R/9/9/9/9/9 b Sb4gs3n4l17p 1"
hope = "9/9/9/9/4k4/9/3+PP4/9/9 b 4G2r2b4s4n4l16p 1"
hope_reply = hope+" moves 6g5f 5e4d G*4e 4d3c G*3d"
easy15 = "4pg3/2SSk2g1/5pp2/9/9/9/9/9/9 b 2RBb2g2s4n4l15p 1"
rook_check = "9/7k1/5B3/9/5B1G1/9/9/9/9 b R 1 moves R*3b"
material = "9/6Rk1/5B3/9/7GP/9/9/9/9 w G 1"
lap = "6+R2/8k/6P2/4G2G1/3P3p1/9/9/9/9 b Pp 1"
fan = "2+P6/+rb2n4/1k1gg4/3ln+pp1B/2+RS1p2s/L1plS4/lNg6/S8/P7G b NP11p 377"
sanretsu = "1pp3r2/1gS1P4/4B2+p1/p7l/8P/2L2+B1+ss/L2S3kN/Gg2N4/+P1P2K3 b Lrg2n10p 191"
sanretsu_start = "1pp3r1B/1gS1P2g1/1+p+R4+p1/p+p+P5l/kb+Pppp2P/2L1l3s/+lP1S1Ns1N/Gg1NN4/+P1P2K3 b 2p 1"
niretsu = "1pp3r1B/1gS1P2g1/1+p+R4+p1/p+p+P5+n/kb+Pppp2+P/2L1l3s/+lP1S1Ns1l/Gg1NN4/+P1P2K3 b 2p 1"
sanretsu188 = "1pp3r2/1gS1P4/4B2+p1/p7l/8P/2L1+B1kGs/L2S2s1N/Gg2N4/+P1P2K3 w Lr2n10p 188"
moving_silver = "9/9/9/7+B1/9/7sk/9/7GR/9 w - 1"
bushi17 = "6+R2/8n/5+B1kp/5g1+b1/9/9/9/9/9 b RP3g4s3n4l16p 1"
bushi29 = "4p1S1l/6S1k/5pPpp/4R+R2s/9/9/9/9/9 b L2b4gs4n2l13p 1"
z8 = "4+bn1g1/5kpPl/2l1b1s2/3+l1N1GP/4G1+P1N/5L3/9/1+r7/R8 b GP3sn13p 1"
z8_tail = "5n1g1/7kl/2l2+P3/3+l2p1P/8N/5L3/2+r6/9/R8 b 2b3g4s2n15p 23"
z99 = "k1+P4n1/2L+P2sL1/r4+P+P1P/+BpP+Pl1+Rg1/NP1S+PP+p1g/2L+p1g+P1+P/Ps1G1+P1N1/1sN1P4/B8 b - 1"
z100 = "g3p3+r/3lPG3/1s4ppp/1l1B4P/L2b1kPl1/3+p3+R+p/3+p2+s1S/+NP+p1gS3/1g+p2P3 b 4P3n 1"
rejoin = "5l1k1/5gl2/5ssl1/5bsgl/7pp/9/9/9/9 b 2RB2GSP4n15p 1"
resist = "8n/4+P4/4SPppp/4bbk2/4+R4/8+p/9/9/9 b R4g3s3n4l12p 1"
frontier = "1+P1G5/1LPPLG3/L1+P1GNS+P1/1P2RP+P+P+B/1NS1PS1P+P/3+P+PNP2/PN1L1S2+R/G8/B2k1+P+P2 b - 1"
protected_block = "7Sk/4+Bg1L1/8+r/6LLG/3s5/5GlS1/5RgsN/7N1/5bN1N b 18p 1"
over_limit = "9/9/3R5/9/9/P1P1pPP1P/NPB1SGNP1/1p4Sk1/L4G2L b rb2g2s2n2l9p 1"


def test(e):
    e.send("usi")
    hello = e.until("usiok")
    assert "id name Toki\nid author Toki Onjoji" in hello
    assert hello.count("option name ") == 6
    assert "USI_Hash type spin default 128 min 64 max 2048" in hello
    assert "OPTIMAL_MODE type check default true" in hello
    assert "OPTIMAL_LIMIT type spin default 17" in hello
    for key in ("COMPLETE", "THEMATIC", "HISTORICAL"):
        assert key+"_MODE type check default false" in hello
    e.set("USI_Hash", 64)
    e.send("isready")
    assert e.until("readyok") == "readyok"
    e.send("usinewgame")
    msg = e.solve(one, "G*1b")
    assert msg.splitlines()[:4] == ["info string 先手の詰みを探索します。", searching, found, optimizing]
    assert " depth 0 seldepth 1 score mate + pv G*1b" in msg
    assert " depth 1 score mate 1 pv G*1b" in msg and "最終手の別解なし" in msg
    e.send("go mate typo")
    assert "入力エラー" in e.until("checkmate timeout")
    assert "最終手の別解あり（15通り）" in e.solve(rook_finishes)
    # Only the horse can take a block on 2h. The checking lance
    # allows an escape. Test the rule even without completeness.
    assert "5手、駒余り" in e.solve(sanretsu, "L*2i P*2h 4f2h 2g3f 2h4f")
    assert "2手、駒余り" in e.solve(moving_silver)
    assert "逃れ" in e.solve(sanretsu+" moves L*2i P*2h 2i2h", "nomate")
    e.set("THEMATIC_MODE", "true")
    msg = e.solve(sanretsu)
    assert "3手、駒余らず" in msg and "王手した駒と別の駒で取る無駄合" in msg
    assert all("（"+p+"*2h） ▲２八馬（4f2h）" in msg for p in "PGR")
    assert "詰上がりで" in e.solve(moving_silver, "")
    # A second capturer may also work. The checking slider takes
    # priority, even for a discovered check or a promoting capture.
    msg = e.solve("8k/9/9/8G/8R/9/9/9/9 b p 1 moves 1d2c")
    assert "別の駒で取る" not in msg
    # A repeated exchange on 8d outlasts the flight to 9b.
    msg = e.solve(sanretsu_start)
    assert "擬最善" in msg and "193手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[160:163] == ["R*8d", "7e8d", "9c8d"]
    assert msg.count("別の駒で取る無駄合　192手目") == 3
    # The alternative 8e8f yields in 22 plies including the flight.
    e.set("OPTIMAL_LIMIT", 22)
    msg = e.solve(niretsu)
    assert "185手、駒余らず" in msg and msg.splitlines()[-1].split()[100] == "8e8d"
    e.set("THEMATIC_MODE", "false")
    # The interpositions on 9e are futile. The silver on 9f is a real tie.
    e.set("OPTIMAL_LIMIT", 4095)
    msg = e.solve(z99, seconds=120)
    assert "117手、駒余らず" in msg
    silver_reply = msg.splitlines()[-1].split()[34]
    assert silver_reply in {"8g9f", "8g9f+"}
    assert tied_replies(msg) == {34: {"8g9f", "8g9f+"} - {silver_reply}}
    # Three tokins can take the knight. Two remain on the next circuit.
    msg = e.solve(z100, seconds=180)
    assert "611手、駒余らず" in msg
    pv = msg.splitlines()[-1].split()
    captures = {"6f7g", "6g7g", "7h7g"}
    assert {pv[260], pv[346], pv[432]} == captures
    assert tied_replies(msg) == {260: captures - {pv[260]}, 346: {pv[432]}}
    e.set("OPTIMAL_LIMIT", 17)
    e.solve(one.replace(" G ", " - "), "nomate")
    assert "すでに詰んで" in e.solve(one+" moves G*1b", "")
    assert "すでに詰んで" in e.solve("7sk/9/7GR/9/9/9/9/9/9 w - 1", "")
    msg = e.solve(escape, "nomate")
    assert "逃れ" in msg and " pv 1a1b" in msg
    e.send("go btime 60000 wtime 60000 byoyomi 30000")
    assert e.until("bestmove") == "bestmove resign"
    msg = e.solve(silver+" moves S*1c")
    assert " depth 0 seldepth 2 score mate - pv " in msg and " depth 2 score mate -2" in msg
    msg = e.solve(rook_check)
    assert tied_replies(msg) == {1: {"2b2a", "2b1c"}} and "希望限定" not in msg
    # All four king moves allow mate in one. Only 1a and 2a leave no gold.
    assert tied_replies(e.solve(material, "2b1a G*1b")) == {1: {"2b2a"}}
    for escape_move in ("2b1c", "2b2c"):
        assert "1手、駒余り" in e.solve(material+" moves "+escape_move)
    assert "先行局面" in e.solve("9/9/9/9/5+B3/9/6k2/9/9 b lp 1 moves 4e4f 3g2g 4f4e 2g3g", "nomate")
    e.send("position startpos moves 7g7f 3c3d\ngo mate 1000")
    assert "入力エラー" not in e.until("checkmate")
    e.send("position startpos moves P*5e\ngo mate 1000")
    invalid = e.until("checkmate")
    assert "入力エラー" in invalid and invalid.endswith("checkmate timeout")
    e.send("position sfen 9/9/9/9/9/9/9/9/9 b - 1\ngo mate infinite")
    assert "後手玉がありません" in e.until("checkmate")

    # A short guide may underestimate the defense. At ply 6 the silver
    # yields in the window, while the knight block survives it.
    msg = e.solve(resist)
    assert "擬最善" in msg and "35手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[6] == "N*3e"
    # Both king moves survive the 17-ply comparison including the
    # defence. On the tentative line 3e4e allows a mate in exactly
    # 17 more plies with surplus. Try 3e2f once, keeping the limit.
    msg = e.solve(frontier)
    assert "擬最善" in msg and "51手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[26] == "3e2f"
    # 3b is adjacent to the king, but the lance on 3d guards it.
    # Switching from L*3b to P*3b changes the material tiebreak.
    msg = e.solve(protected_block)
    assert "擬最善" in msg and "25手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[8] == "P*3b"
    # Working back from the end of the proof can settle a whole
    # line longer than the local limit. A clipped lower bound alone
    # must never be reported as an exact length.
    e.set("OPTIMAL_LIMIT", 31)
    msg = e.solve(resist)
    assert "詰み（最善手順）" in msg and "35手、駒余らず" in msg
    msg = e.solve(over_limit)
    assert "擬最善" in msg and "43手、駒余らず" in msg
    # An immediate join against ONE response is insufficient. With
    # seven plies all the other responses can be mated as well.
    e.set("OPTIMAL_LIMIT", 5)
    msg = e.solve(rejoin)
    assert "短縮を発見" not in msg and "23手、" in msg
    e.set("OPTIMAL_LIMIT", 7)
    msg = e.solve(rejoin)
    assert "13手目に短縮を発見" in msg and "16手目直後に合流" in msg
    assert "23手から21手" in msg and "擬最善" in msg
    assert " depth 0 seldepth 23 score mate + pv " in msg and " depth 21 score mate + pv " in msg
    assert msg.splitlines()[-1].split()[13:15] == ["G*2b", "1a2b"]

    e.set("OPTIMAL_LIMIT", 1)
    msg = e.solve(hope)
    assert "擬最善" in msg and "OPTIMAL_LIMIT" in msg and "9手" in msg
    assert "この手順は擬最善です。\ninfo string 擬最善では、" in msg
    assert "変同" not in msg
    e.set("OPTIMAL_MODE", "false")
    assert "変同" not in e.solve(rook_check)
    msg = e.solve(one, "G*1b")
    assert "手順例" in msg and optimizing not in msg
    assert "最終手の別解あり（1通り）" in e.solve(two_finishes)
    # Fourteen other rook drops allow only futile interpositions.
    assert "最終手の別解あり（15通り）" in e.solve(rook_finishes)
    # Full verification overrides both switches.
    e.set("COMPLETE_MODE", "true")
    msg = e.solve(two_finishes)
    assert optimizing in msg and msg.count(" depth 0 seldepth 1 score mate + pv G*1b") == 1
    assert "最終手の別解あり（1通り）" in msg and "１手駒余らず" in msg and "結果は完全作" in msg
    msg = e.solve(two_finishes.replace(" G ", " 2G "))
    assert "最終手の別解あり（1通り）" in msg and "１手駒余りの余詰" in msg and "結果は不完全作" in msg
    msg = e.solve(hope)
    assert "希望限定" in msg and "6手目" in msg and "結果は完全作" in msg
    assert "擬最善" not in msg
    assert tied_replies(msg)[6] == {"3c2b", "3c4b"}
    # On a checked root, verification selects a different first move.
    msg = e.solve(hope_reply)
    assert msg.splitlines()[-1].split()[1] == "3c3b" and "結果は完全作" in msg
    assert tied_replies(msg)[1] == {"3c2b", "3c4b"} and "希望限定" in msg and "2手目 ▲３三金打" in msg
    msg = e.solve(rook_check)
    assert tied_replies(msg) == {1: {"2b2a", "2b1c"}} and "結果は完全作" in msg
    msg = e.solve(rook_check.replace(" R ", " RP "))
    assert tied_replies(msg) == {1: {"2b2a", "2b1c"}} and "結果は不完全作" in msg
    assert "打場所非限定" in e.solve("8k/9/5r1+PK/9/9/9/9/9/9 b Brb4g4s4n4l17p 1")
    msg = e.solve(silver)
    assert "最終手の別解あり（2通り）" in msg and "成生非限定" in msg and "不完全作" in msg
    assert "余詰" in e.solve(bishop)
    assert "不完全作" in e.solve(sanretsu)
    assert "7手、駒余り" in e.solve(bushi17)
    assert "9手、駒余り" in e.solve(bushi29)
    msg = e.solve(z8_tail)
    assert "余詰" in msg and "4c3b" in msg and "結果は不完全作" in msg
    e.set("THEMATIC_MODE", "true")
    assert "着手非限定" in e.solve(silver)
    assert "結果は完全作" in e.solve(sanretsu)
    # A competing rook capture returns to several earlier positions.
    # Its refutation must also work when no solution was supplied.
    msg = e.solve(niretsu)
    assert "185手、駒余らず" in msg and "結果は完全作" in msg, msg
    # The backward pass tests short local variations late in this long line.
    # The displayed depth must include the already played prefix.
    samples = re.findall(r" depth (\d+) seldepth (\d+) score mate \+ pv ", msg)
    assert any(int(n)//2 < int(d) < int(n) for d, n in samples), samples
    assert "成生非限定　171手目" in msg and "擬最善" not in msg
    assert msg.count("別の駒で取る無駄合　184手目") == 3
    assert msg.splitlines()[-1].split()[100] == "8e8d"
    msg = e.solve(bushi29)
    assert "7手、駒余らず" in msg and "△３四歩合（P*3d） ▲３四飛（5d3d）" in msg
    assert "結果は完全作" in msg
    msg = e.solve(bishop)
    assert "嫌がらせ不成" in msg and "結果は完全作" in msg
    msg = e.solve(z8_tail)
    assert "手順前後" in msg and "成生非限定" in msg and "結果は完全作" in msg
    e.set("THEMATIC_MODE", "false")
    msg = e.solve(fan)
    assert "13手、駒余り" in msg and "不完全作" in msg
    e.set("HISTORICAL_MODE", "true")
    msg = e.solve(sanretsu)
    assert "結果は完全作" in msg and "２手変長" in msg and "全5手" in msg and "別の駒で取る" not in msg
    # Both forms of the silver at ply 188 encounter their own
    # extension at ply 192. Neither is an extension at ply 188.
    msg = e.solve(sanretsu188)
    extensions = [s for s in msg.splitlines() if "２手変長" in s]
    assert len(extensions) == 3 and all("5手目" in s for s in extensions), msg
    assert tied_replies(msg) == {1: {"3g2f+"}, 5: {"2g1h"}}
    # Re-evaluating a long physical proof must discard both forms of
    # the extension without discounting either silver defence itself.
    msg = e.solve(sanretsu_start)
    assert "193手、駒余らず" in msg and "結果は完全作" in msg
    assert msg.count("２手変長　") == msg.count("２手変長　192手目") == 3
    # Both initial dragon placements are five plies when the later
    # two-ply extension is also confirmed on the alternative board.
    msg = e.solve(bushi17)
    assert "打場所非限定" in msg and "２手変長" in msg and "結果は完全作" in msg, msg
    # From 2a, capturing an interposition on 2b gives the other
    # placement's virtual board. Apply its own extension there too.
    for dragon in ("3a2a", "3a2b"):
        msg = e.solve(bushi17+" moves "+dragon, "2c1d P*1e 1d1e R*1f")
        assert "２手変長　3手目" in msg and "全6手" in msg and "結果は完全作" in msg, msg
    msg = e.solve(fan)
    assert "11手、駒余らず" in msg and "２手変長" in msg and "結果は完全作" in msg
    msg = e.solve(fan+" moves 8g9e")
    assert "詰まされ" in msg and "10手" in msg and "２手変長" in msg
    e.set("OPTIMAL_MODE", "true")
    e.set("COMPLETE_MODE", "false")
    e.set("OPTIMAL_LIMIT", 6)
    msg = e.solve(bushi17+" moves 3a2a", "2c1d P*1e 1d1e R*1f")
    assert "最善手順" in msg and "２手変長　3手目" in msg
    e.set("OPTIMAL_LIMIT", 17)
    assert "復元型無駄合" in e.solve(lap, "3a4b 1b1a P*1b 1a2a 4b3b")
    e.set("HISTORICAL_MODE", "false")
    assert "7手、駒余り" in e.solve(lap)

    e.send("position sfen "+one+"\ngo infinite")
    check_stats(e.until("info string 最終手の別解なし").splitlines())
    e.send("isready")
    assert "bestmove" not in e.until("readyok")
    e.send("stop")
    assert e.until("bestmove").endswith("bestmove resign")
    # USI mate has its own result verb, including interruption.
    e.send("position sfen "+z8+"\ngo mate 1")
    timeout = e.until("checkmate")
    assert timeout.endswith("checkmate timeout") and "詰不詰は未確定" in timeout
    check_output(timeout)
    e.send("go mate infinite")
    tick = e.until("info time ", 30)
    next_tick = e.until("info time ", 30)
    for update in (tick, next_tick):
        assert " seldepth " in update and " score cp " in update and " pv " in update, update
    assert "\n" not in next_tick, next_tick
    e.send("stop")
    stopped = e.until("checkmate", 5)
    assert "nomate" not in stopped, stopped
    check_output("\n".join((tick, next_tick, stopped)))
    e.send("stop\nisready")
    assert e.until("readyok") == "readyok"
    # stop after a proof must preserve the line, with no claim of
    # optimality or completeness for an interrupted follow-up search.
    e.set("COMPLETE_MODE", "true")
    e.send("position sfen "+z99+"\ngo mate infinite")
    proof = e.until(optimizing)
    assert proof.splitlines().count(found) == 1
    e.send("stop")
    interrupted = e.until("checkmate", 5)
    check_output(proof+"\n"+interrupted)
    assert "完全性は未確定" in interrupted and "結果は完全" not in interrupted
    assert "手順例" in interrupted and "擬最善" not in interrupted
    assert len(interrupted.splitlines()[-1].split()) == 118
    # The score is proven before verification chooses a line and lists its ties.
    e.send("position sfen "+easy15+"\ngo mate infinite")
    proof = e.until("info time ")
    tick = e.until("info time ")
    assert " score mate 7 pv " in tick, tick
    e.send("stop")
    interrupted = e.until("checkmate", 5)
    check_output("\n".join((proof, tick, interrupted)))
    assert "（最善手順）" in interrupted and "変同の確認は完了していません" in interrupted
    assert "完全性は未確定" in interrupted
    e.set("COMPLETE_MODE", "false")
    e.solve(one, "G*1b")
    e.send("gameover win\nusinewgame\nposition sfen "+z8+"\ngo mate infinite")


session = Session()
try:
    test(session)
finally:
    session.close()

# Benchmarks measure elapsed time even when there is no PV.
session = Session(metrics=True)
try:
    session.send("usi\nsetoption name USI_Hash value 64\nisready")
    session.until("readyok")
    session.send("position sfen "+one.replace(" G ", " - ")+"\ngo mate infinite")
    text = session.until("checkmate")
    assert "info time " in text and " nodes " in text and " pv " not in text
    assert text.endswith("checkmate nomate")
finally:
    session.close()
