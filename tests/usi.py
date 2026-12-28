"""End-to-end checks against a running USI engine, using the standard library."""
from pathlib import Path
from queue import Queue, Empty
import re
import subprocess
import sys
import threading
import time

import kifu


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
        check_output(text, fen)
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
confirmed = "info string ******** 最善手順が確定しました ********"
provisional = "info string ******** 擬最善手順が確定しました ********"
verifying = "info string 完全性を判定中"
variation = re.compile(r"^info string (\d+)手目の変化 ([▲△]\S+) を検討中$", re.M)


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


def tied_replies(text, fen=None):
    ties = {}
    moves = text.splitlines()[-1].split()[1:]
    for ply, line in re.findall(r"^info string 変同　(\d+)手目 (.*)$", text, re.M):
        assert "（最善手順）" in text and "△" in line, text
        ply = int(ply)
        choices = ties.setdefault(ply, set())
        pos = kifu.Position(fen, moves[:ply-1]) if fen else None
        for name in line.split("　")[0].split("、"):
            move = pos.usi(name) if pos else name
            assert move != moves[ply-1] and move not in choices, line
            choices.add(move)
    return ties


def check_output(text, fen=None):
    lines = text.splitlines()
    check_stats(lines)
    tied_replies(text, fen)
    if fen:
        list(kifu.alternatives(fen, text))
    for line in lines:
        if line.startswith("info string "):
            assert not re.search(r"(?:[PLNSGBR]\*|[1-9][a-i])[1-9][a-i]", line), line
            assert "最終手の別解" not in line, line
    assert lines.count(confirmed) + lines.count(provisional) <= 1, text
    if "（最善手順）" in text:
        assert confirmed in lines and lines.index(optimizing) < lines.index(confirmed), text
    if "（擬最善）" in text:
        assert provisional in lines and lines.index(optimizing) < lines.index(provisional), text
    if optimizing not in lines and verifying not in lines:
        assert confirmed not in lines and provisional not in lines, text
    assert lines.count(searching) == 1, text
    assert lines.count(optimizing) <= 1, text
    assert lines.count(verifying) <= 1, text
    if verifying in lines:
        assert lines[lines.index(verifying)-1] == confirmed, text
        if " pv " in text:
            assert lines.index(optimizing) < lines.index(verifying), text
        first = lines[lines.index(verifying)+1]
        assert re.search(r" score mate -?\d+(?: pv |$)", first), first
    for i, line in enumerate(lines):
        if "手目の変化" in line:
            match = variation.fullmatch(line)
            assert match, line
            assert optimizing in lines[:i] and lines[i+1].startswith("info time "), text
            pv = lines[i+1].partition(" pv ")[2].split()
            ply = int(match[1])
            assert 1 <= ply <= len(pv), line
            if fen:
                # In particular, while testing a different tied reply,
                # the sampled PV must reach the board of this variation.
                kifu.Position(fen, pv[:ply-1]).usi(match[2])
    assert not any(word in text for word in (
        "変化の上限", "手目から", "詰否", "節点",
        "強制合流を検査中", "候補手", "初形の詰みを確認済み")), text
    assert not any(" nodes " in s or " nps " in s for s in lines if s.startswith("info string ")), text
    assert ("最善手順と手数や駒余りが異なる" in text) == ("（擬最善）" in text), text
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
early_dual = "9/6B2/5S2k/9/6L2/9/9/9/9 b G 1"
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
long_flight = "4k4/9/9/9/+P3+P3+P/9/9/9/9 b 3G11P2r2bg4s4n4l4p 1"
flight_choice = "2+l6/1P7/+P8/1N7/+PN7/+p8/3+B5/1L4+R2/k6+p1 b 4Prb4g4s2n2l9p 61"
short_flight = "2+l6/1P7/+P8/1N7/+PN7/+p8/3+B5/kL7/7+R1 b 5Prb4g4s2n2l9p 63"
short_attack = "9/6B2/9/3p5/6p+pn/9/8p/5Sk2/8P b RBGLr3g3s3n3l13p 1"
z68 = "9/9/8l/5p3/3Sg1n1+R/6p+s1/6NGR/4+B1l1p/6k1+b b GS2Pgs2n2l13p 1"
long_block = "+n+Pg+p5/1p1+P5/1SS2N3/+p2n1P3/3+P1L3/5+p3/3+pl1Skg/7+r1/6G1B b Srbgn2l9p 1"
two_blocks = "4p1nnl/6g2/3p5/5+Rlkp/4Pp1p1/4l1P1P/6B2/5S1R1/7NL b GSb2g2sn10p 1"
prefix_return = "1+NS6/1+N1L5/1S3+L2R/2GLN1S2/6S1B/3R3G1/6G1G/4B4/3N1L2k b 18p 1"


def test(e):
    e.send("usi")
    hello = e.until("usiok")
    assert "id name Toki\nid author Toki Onjoji" in hello
    assert hello.count("option name ") == 7
    assert "USI_Hash type spin default 128 min 64 max 2048" in hello
    assert "OPTIMAL_MODE type check default true" in hello
    assert "OPTIMAL_LIMIT type spin default 17" in hello
    assert "DUAL_LIMIT type spin default 0 min 0 max 9999" in hello
    assert "RAGYOKU" not in hello
    for key in ("COMPLETE", "THEMATIC", "HISTORICAL"):
        assert key+"_MODE type check default false" in hello
    # This diagram has a 129-ply physical proof. Its improved 121-ply
    # line should be visible before verification. A stop during verification
    # must then return the exact line, even without a final verdict.
    e.set("COMPLETE_MODE", "true")
    e.send("isready")
    assert e.until("readyok") == "readyok"
    e.send("usinewgame\nposition sfen 2l+Pn+P1b1/+P3g1s+Pb/3+P3P1/1lN2+P1k1/4ggPrp/"
           "+P1Nr3+P1/s+P1g1P1NL/1+P4l+P+P/1+P+P2SS2 b - 1\ngo mate infinite")
    first = e.until(verifying, 150)
    lengths = [int(n) for n in re.findall(r" seldepth (\d+) score mate \+ pv ", first)]
    assert lengths[0] == 129 and lengths[-1] == 121 and variation.search(first), first
    assert 129 not in lengths[lengths.index(121):], lengths
    exact = e.until("info time ")
    assert " score mate 121 pv " in exact
    comparing = e.until("info time ", 30)
    assert variation.search(comparing), comparing
    assert comparing.endswith(" pv "+exact.split(" pv ")[1])
    e.send("stop")
    end = e.until("checkmate")
    check_output("\n".join((first, exact, comparing, end)))
    assert end.endswith("checkmate "+exact.split(" pv ")[1])
    e.set("COMPLETE_MODE", "false")
    e.set("USI_Hash", 64)
    e.send("isready")
    assert e.until("readyok") == "readyok"
    e.send("usinewgame")
    msg = e.solve(one, "G*1b")
    assert msg.splitlines()[:4] == ["info string 先手の詰みを探索します。", searching, found, optimizing]
    assert verifying not in msg
    assert " depth 0 seldepth 1 score mate + pv G*1b" in msg
    assert " depth 1 score mate 1 pv G*1b" in msg and "最終手余詰なし" in msg
    # With 64 MiB the proof table is split only after recovering the
    # strategy. The optimal reply chosen among ties may vary.
    msg = e.solve("9/9/9/9/9/9/8k/9/9 b 3G3SN2r2bgs3n4l18p 1")
    assert "（最善手順）　13手、駒余らず" in msg
    # The chosen tie at move 4 can change the replies at move 6.
    assert {msg.splitlines()[-1].split()[2]} | tied_replies(msg, "9/9/9/9/9/9/8k/9/9 b 3G3SN2r2bgs3n4l18p 1")[2] == {"1g1f", "1g2f"}
    msg = e.solve("9/9/9/9/9/9/8k/9/9 b 3G3SN2r2bgs3n4l18p 1 moves N*2i 1g1f S*2g 1f2e")
    reply = msg.splitlines()[-1].split()[2]
    assert {reply} | tied_replies(msg, "9/9/9/9/9/9/8k/9/9 b 3G3SN2r2bgs3n4l18p 1 moves N*2i 1g1f S*2g 1f2e")[2] == {"2e1d", "2e2d", "2e3d"}
    e.send("go mate typo")
    assert "入力エラー" in e.until("checkmate timeout")
    assert "最終手余詰あり（15通り）" in e.solve(rook_finishes)
    # Only the horse can take a block on 2h. The checking lance
    # allows an escape. Test the rule even without completeness.
    assert "5手、駒余り" in e.solve(sanretsu, "L*2i P*2h 4f2h 2g3f 2h4f")
    assert "2手、駒余り" in e.solve(moving_silver)
    assert "逃れ" in e.solve(sanretsu+" moves L*2i P*2h 2i2h", "nomate")
    e.set("THEMATIC_MODE", "true")
    msg = e.solve(sanretsu)
    assert "3手、駒余らず" in msg and "王手した駒と別の駒で取る無駄合" in msg
    assert all("△２八"+p+"合 ▲２八馬" in msg for p in "歩金飛")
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
    assert tied_replies(msg, z99) == {34: {"8g9f", "8g9f+"} - {silver_reply}}
    # Three tokins can take the knight. Two remain on the next circuit.
    msg = e.solve(z100, seconds=180)
    assert "611手、駒余らず" in msg
    # A long, separate principal line for a tied reply has its own
    # internal move numbers. Report the fork in the GUI's line.
    assert "260手目の変化 △７七と" in msg
    pv = msg.splitlines()[-1].split()
    captures = {"6f7g", "6g7g", "7h7g"}
    assert {pv[260], pv[346], pv[432]} == captures
    assert tied_replies(msg, z100) == {260: captures - {pv[260]}, 346: {pv[432]}}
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
    assert tied_replies(msg, rook_check) == {1: {"2b2a", "2b1c"}} and "希望限定" not in msg
    # All four king moves allow mate in one. Only 1a and 2a leave no gold.
    assert tied_replies(e.solve(material, "2b1a G*1b"), material) == {1: {"2b2a"}}
    for escape_move in ("2b1c", "2b2c"):
        assert "1手、駒余り" in e.solve(material+" moves "+escape_move)
    # From this position a mate would require 5d5e 7e7d, returning
    # to the initial diagram. All options must respect history.
    chase = "+pl+pS1rB1K/1S+lpl1+p2/4nP3/2k6/P3R2pp/+pL2N+P2N/S2PN3g/2gG1p3/2S1G4 b 2Pb4p 73"
    after_two = "+pl+pS1rB1K/1S+lpl1+p2/4nP3/4R4/P1k4pp/+pL2N+P2N/S2PN3g/2gG1p3/2S1G4 b 2Pb4p 75"
    notice = "info string 直前の連続王手の履歴を引き継ぎ、先行局面に戻る手順を除外します。"
    for moves in ("5e5d", "5e5d 7d7e"):
        msg = e.solve(chase+" moves "+moves, "nomate")
        assert msg.count(notice) == 1 and msg.index(notice) < msg.index(searching)
        if moves == "5e5d":
            assert " pv 7d7e" in msg
    msg = e.solve(after_two)
    assert notice not in msg and "\ncheckmate 5d5e " in msg
    msg = e.solve("9/9/9/9/5+B3/9/6k2/9/9 b lp 1 moves 4e4f 3g2g 4f4e 2g3g", "nomate")
    assert notice in msg and "先行局面に戻るため不詰" in msg
    assert notice in e.solve(silver+" moves S*1c")
    assert notice not in e.solve(one, "G*1b")
    for enabled in ("true", "false"):
        for key in ("COMPLETE", "THEMATIC", "HISTORICAL"):
            e.set(key+"_MODE", enabled)
        msg = e.solve(chase+" moves 5e5d 7d7e", "nomate")
        assert msg.count(notice) == 1 and ("検査の結果は不完全作" in msg) == (enabled=="true")
    e.send("position startpos moves 7g7f 3c3d\ngo mate 1000")
    msg = e.until("checkmate")
    assert "入力エラー" not in msg and notice not in msg
    e.send("position startpos moves P*5e\ngo mate 1000")
    invalid = e.until("checkmate")
    assert "入力エラー" in invalid and invalid.endswith("checkmate timeout")
    e.send("position sfen 9/9/9/9/9/9/9/9/9 b - 1\ngo mate infinite")
    assert "後手玉がありません" in e.until("checkmate")

    # Backing up the shortened strategy must reconsider the other
    # king flight. Taking the pawn on 3b here gives only 27 plies.
    msg = e.solve(long_flight)
    assert "擬最善" in msg and "31手、駒余らず" in msg
    pv = msg.splitlines()[-1].split()[1:]
    assert (pv[1], pv[5]) in {("5a4a", "3a2b"), ("5a6a", "7a8b")}
    assert "手数や駒余りが異なることがあります" in msg
    # The two replies on 1i tie in length. The pawn promotion leaves
    # no spare attacker material and is stronger than the king capture.
    msg = e.solve(z68)
    assert "擬最善" in msg and "27手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[8] == "1h1i+"
    # Discounting P*2b takes a comparison beyond the local limit.
    # The limited extra work suffices here, but other checks are open.
    msg = e.solve(long_block)
    assert "擬最善" in msg and "41手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[4] == "2g3g"
    # P*2d is a real defence. It also gives the comparison needed
    # to discount P*3e, even though both replies are interpositions.
    msg = e.solve(two_blocks)
    assert "33手、駒余らず" in msg and msg.splitlines()[-1].split()[4] == "P*2d"
    # At ply 6 the silver yields in the window, while the knight
    # interposition survives it.
    msg = e.solve(resist)
    assert "擬最善" in msg and "35手、駒余らず" in msg
    assert msg.splitlines()[-1].split()[6] == "N*3e"
    # Both king moves survive the 17-ply comparison including the
    # defence. After 3e4e the attack has a mate in 17 with surplus.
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
    msg = e.solve(z68)
    assert "詰み（最善手順）" in msg and "27手、駒余らず" in msg
    msg = e.solve(resist)
    assert "詰み（最善手順）" in msg and "35手、駒余らず" in msg
    # Some longer proofs need no new deep search. The second pass can
    # close the remaining bounds using the unrestricted refutations.
    msg = e.solve(over_limit)
    assert "詰み（最善手順）" in msg and "43手、駒余らず" in msg
    # The 31-ply pass can sometimes close the bounds as well.
    msg = e.solve(long_block)
    assert ("擬最善" in msg or "変同" in msg) and "41手、駒余らず" in msg
    # Prove the same line without the local cutoff, including the
    # long interposition. A different proof can hide a very short win.
    e.set("OPTIMAL_LIMIT", 4095)
    msg = e.solve(long_block)
    assert "（最善手順）　41手、駒余らず" in msg and "擬最善" not in msg
    assert msg.splitlines()[-1].split()[4] == "2g3g"
    # Switching from 31 to 4095 reuses the previous proof. Its first
    # guide should also prefer the flight over the 59-ply series of drops.
    first_pv = next(s for s in msg.splitlines() if " score mate + pv " in s)
    assert first_pv.split(" pv ")[1].split()[3] == "2g3g", msg
    msg = e.solve(short_attack)
    assert "（最善手順）　11手、駒余らず" in msg and "擬最善" not in msg
    # After 3h2i a long physical proof for 9i9h can hide a much
    # shorter mate. The other flight 9i8h is the real resistance.
    msg = e.solve(flight_choice)
    assert "（最善手順）　33手、駒余らず" in msg, msg
    assert msg.splitlines()[-1].split()[1:3] == ["3h2i", "9i8h"], msg
    assert 2 not in tied_replies(msg)
    msg = e.solve(short_flight)
    assert "（最善手順）　17手、駒余り" in msg, msg
    # A proof may already contain G*2b, or the seven-ply pass can
    # force a rejoin. Five plies cannot justify the latter shortcut.
    e.set("OPTIMAL_LIMIT", 5)
    first = e.solve(rejoin)
    assert "短縮を発見" not in first
    assert "23手、" in first or "21手、" in first
    e.set("OPTIMAL_LIMIT", 7)
    msg = e.solve(rejoin)
    if "23手、" in first:
        assert "13手目に短縮を発見" in msg and "16手目直後に合流" in msg
        assert "23手から21手" in msg and " depth 0 seldepth 23 score mate + pv " in msg
    else:
        assert "短縮を発見" not in msg and " depth 0 seldepth 21 score mate + pv " in msg
    assert "擬最善" in msg and " depth 21 score mate + pv " in msg
    assert msg.splitlines()[-1].split()[13:15] == ["G*2b", "1a2b"]

    e.set("OPTIMAL_LIMIT", 1)
    msg = e.solve(hope)
    # At one ply the proof can retain a longer attack at move 7.
    assert "擬最善" in msg and "OPTIMAL_LIMIT" in msg
    assert msg.splitlines()[-1].split()[1:7] == ["6g5f", "5e4d", "G*4e", "4d3c", "G*3d", "3c2b"]
    assert "9手、駒余らず" in msg or "13手、駒余らず" in msg
    assert "この手順は擬最善です。\ninfo string 擬最善では、" in msg
    assert "変同" not in msg
    e.set("OPTIMAL_MODE", "false")
    assert "変同" not in e.solve(rook_check)
    msg = e.solve(one, "G*1b")
    assert "手順例" in msg and optimizing not in msg
    assert "最終手余詰あり（1通り）" in e.solve(two_finishes)
    # Fourteen other rook drops allow only futile interpositions.
    assert "最終手余詰あり（15通り）" in e.solve(rook_finishes)
    # Full verification overrides both switches.
    e.set("COMPLETE_MODE", "true")
    msg = e.solve(two_finishes)
    assert optimizing in msg and msg.count(" depth 0 seldepth 1 score mate + pv G*1b") == 1
    assert verifying in msg and msg.index(verifying) < msg.index("完全性検査の結果")
    assert "最終手余詰あり（1通り）" in msg and "１手駒余らず" in msg and "結果は完全作" in msg
    msg = e.solve(two_finishes.replace(" G ", " 2G "))
    assert "最終手余詰あり（1通り）" in msg and "１手駒余りの余詰" in msg and "結果は不完全作" in msg
    msg = e.solve(hope)
    assert "希望限定" in msg and "6手目" in msg and "結果は完全作" in msg
    assert "9手、駒余らず" in msg
    assert "擬最善" not in msg
    assert tied_replies(msg, hope)[6] == {"3c2b", "3c4b"}
    # One reply in the unrestricted proof of 3h4h can return to
    # the prefix. The check on move 7 really is a dual.
    msg = e.solve(prefix_return)
    assert "結果は不完全作" in msg and "21手、駒余らず" in msg
    assert "余詰　11手目" not in msg and "余詰　7手目" in msg
    # Three optimal continuations at ply 17 give different sets of
    # duals. On the dragon lines the other dragon move is a placement
    # choice. Check the actual moves on the selected continuation.
    choice = msg.splitlines()[-1].split()[17]
    later = {
        "6f6h": [(17, "1i1h"), (17, "1i2h"), (19, "2g3g")],
        "1i2h": [(17, "6f6h"), (19, "2h5h"), (19, "4g3h"), (19, "4g5h")],
        "1i1h": [(17, "6f6h"), (19, "1h5h"), (19, "4g3h")],
    }
    alternatives = list(kifu.alternatives(prefix_return, msg))
    assert all(line for _, _, line in alternatives), msg
    assert sorted((n, m) for n, m, _ in alternatives) == [(7, "2g2h")] + later[choice], msg
    if choice != "6f6h":
        assert "打場所非限定　17手目" in msg, msg
    # On a checked root, verification selects a different first move.
    msg = e.solve(hope_reply)
    assert msg.splitlines()[-1].split()[1] == "3c3b" and "結果は完全作" in msg
    assert tied_replies(msg, hope_reply)[1] == {"3c2b", "3c4b"} and "希望限定" in msg and "2手目 ▲３三金打" in msg
    # The first rejected line is not a verdict. Check all tied replies
    # before stopping, even with the defender at the root.
    rooks = "4k4/9/3R1R3/9/9/9/9/9/9 b - 1"
    fork = rooks+" moves 4c5c 5a4a 6c6a"
    ended = "件確認したため、検査を終了"
    def duals(text):
        return set(re.findall(r"^info string 余詰　(\d+手目 \S+ ／ \S+)", text, re.M))

    # After 1c1b, 1d2c and 3b2c+ both win in seven plies. A later
    # dual belongs to 1d2c. Check that branch explicitly even when
    # the mating proof chooses 3b2c+ as its main check. Backtrack to
    # the tied defence 1c2b even with the first-dual cap.
    msg = e.solve(early_dual+" moves G*1d 1c1b")
    assert "結果は不完全作" in msg and "7手、駒余らず" in msg
    assert any(d.startswith("1手目") and "▲２三金" in d and "▲２三角成" in d for d in duals(msg))
    gold = msg.splitlines()[-1].split()[1] == "1d2c"
    assert any(d.startswith("5手目") for d in duals(msg)) == gold
    gold_line = e.solve(early_dual+" moves G*1d 1c1b 1d2c")
    assert any(d.startswith("4手目") for d in duals(gold_line))
    for n in (1, 0):
        e.set("DUAL_LIMIT", n)
        msg = e.solve(early_dual)
        assert "結果は完全作" in msg and "希望限定" in msg and not duals(msg)
        assert tied_replies(msg, early_dual)[2] == {"1c1b"} and ended not in msg
        assert msg.splitlines()[-1].split()[1:4] == ["G*1d", "1c2b", "3b2c+"]

    for fen in (rooks, fork):
        full = e.solve(fen)
        # With either defence optimal, the 4b branch has two duals
        # at the fork, and the 3b branch three.
        reply = full.splitlines()[-1].split()[1 if fen == fork else 4]
        count = {"4a4b": 2, "4a3b": 3}[reply] + (fen == rooks)
        assert len(duals(full)) == count and ended not in full, full
        earlier = set()
        for n in (1, 2, 3, 4, 9999):
            e.set("DUAL_LIMIT", n)
            msg = e.solve(fen)
            assert "結果は不完全作" in msg and "中断" not in msg
            assert (ended in msg) == (n <= count), msg
            assert msg.count("info string 余詰　") == min(count, n), msg
            assert len(duals(msg)) == min(count, n) and earlier <= duals(msg) <= duals(full), msg
            assert msg.splitlines()[-1] == full.splitlines()[-1]
            assert tied_replies(msg) == tied_replies(full)
            if n == 1:
                single = msg
            earlier = duals(msg)
        if fen == fork:
            assert "余詰　2手目" in single and "希望限定" not in single
            assert {single.splitlines()[-1].split()[1]} | tied_replies(single, fork)[1] == {"4a4b", "4a3b"}
        else:
            assert "余詰　1手目" not in single
        e.set("DUAL_LIMIT", 0)
    # The immediate surplus mates from a surplus line are also capped.
    for n in (1, 2):
        e.set("DUAL_LIMIT", n)
        msg = e.solve(rook_check.replace(" R ", " RP "))
        assert msg.count("１手駒余りの余詰") == n and ended in msg, msg
    e.set("DUAL_LIMIT", 1)
    for fen, ply in ((hope, 6), (hope_reply, 1)):
        msg = e.solve(fen)
        assert "結果は完全作" in msg and "希望限定" in msg and ended not in msg
        assert msg.splitlines()[-1].split()[ply] == "3c3b"
    for fen in (two_finishes, "4k4/9/4B4/9/9/9/9/9/9 b 2G 1"):
        msg = e.solve(fen)
        assert "結果は完全作" in msg and ended not in msg
    e.set("THEMATIC_MODE", "true")
    for fen, kind in ((silver, "着手非限定"), (bishop, "嫌がらせ不成"), (z8_tail, "手順前後")):
        msg = e.solve(fen)
        assert kind in msg and ended not in msg and "結果は完全作" in msg, msg
    e.set("THEMATIC_MODE", "false")
    e.set("HISTORICAL_MODE", "true")
    msg = e.solve(bushi17)
    assert "打場所非限定" in msg and "２手変長" in msg and "結果は完全作" in msg and ended not in msg, msg
    msg = e.solve(fork)
    assert msg.count("info string 余詰　") == 1 and "結果は不完全作" in msg and ended in msg, msg
    e.set("HISTORICAL_MODE", "false")
    e.set("COMPLETE_MODE", "false")
    msg = e.solve(rooks)
    assert ended not in msg and "完全性検査" not in msg and "手順例" in msg
    e.set("COMPLETE_MODE", "true")
    e.set("DUAL_LIMIT", 0)
    msg = e.solve(rook_check)
    assert tied_replies(msg, rook_check) == {1: {"2b2a", "2b1c"}} and "結果は完全作" in msg
    msg = e.solve(rook_check.replace(" R ", " RP "))
    assert tied_replies(msg, rook_check) == {1: {"2b2a", "2b1c"}} and "結果は不完全作" in msg
    assert "打場所非限定" in e.solve("8k/9/5r1+PK/9/9/9/9/9/9 b Brb4g4s4n4l17p 1")
    msg = e.solve(silver)
    assert "最終手余詰あり（2通り）" in msg and "成生非限定" in msg and "不完全作" in msg
    assert "余詰　" in e.solve(bishop)
    assert "不完全作" in e.solve(sanretsu)
    assert "7手、駒余り" in e.solve(bushi17)
    assert "9手、駒余り" in e.solve(bushi29)
    msg = e.solve(z8_tail)
    assert "余詰　" in msg and "▲３二と" in msg and "結果は不完全作" in msg
    e.set("THEMATIC_MODE", "true")
    assert "着手非限定" in e.solve(silver)
    assert "結果は完全作" in e.solve(sanretsu)
    # A competing rook capture returns to several earlier positions.
    # Its refutation must also work when no solution was supplied.
    # Full verification has to see the long proof from the very start.
    msg = e.solve(niretsu)
    assert "手以内の詰み" not in msg
    assert "185手、駒余らず" in msg and "結果は完全作" in msg, msg
    assert variation.search(msg) and verifying in msg
    # The backward pass tests short local variations late in this long line.
    # The displayed depth must include the already played prefix.
    samples = re.findall(r" depth (\d+) seldepth (\d+) score mate \+ pv ", msg)
    assert any(int(n)//2 < int(d) < int(n) for d, n in samples), samples
    assert "成生非限定　171手目" in msg and "擬最善" not in msg
    assert msg.count("別の駒で取る無駄合　184手目") == 3
    assert msg.splitlines()[-1].split()[100] == "8e8d"
    msg = e.solve(bushi29)
    assert "7手、駒余らず" in msg and "△３四歩合 ▲３四飛" in msg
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
    assert tied_replies(msg, sanretsu188) == {1: {"3g2f+"}, 5: {"2g1h"}}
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
    check_stats(e.until("info string 最終手余詰なし").splitlines())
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
    assert int(re.search(r" nodes (\d+) ", next_tick)[1]) - int(re.search(r" nodes (\d+) ", tick)[1]) == 2**21
    e.send("stop")
    stopped = e.until("checkmate", 5)
    assert "nomate" not in stopped, stopped
    check_output("\n".join((tick, next_tick, stopped)))
    e.send("stop\nisready")
    assert e.until("readyok") == "readyok"
    # The only king move is 1a1b. The two thresholds remain infinite
    # below it, so the root alone would keep showing its initial 1.
    forced = "6K1k/8P/9/9/9/9/9/9/9 w 2G4SNL2r2b2g3n3l17p 1"
    e.send("position sfen "+forced+"\ngo mate infinite")
    tick = e.until("info time ", 30)
    next_tick = e.until("info time ", 30)
    for line in (tick, next_tick):
        value = re.search(r"score cp (\d+) pv 1a1b ", line)
        assert value and int(value[1]) > 1, line
    e.send("stop")
    stopped = e.until("checkmate", 5)
    assert stopped.endswith("checkmate timeout")
    check_output("\n".join((tick, next_tick, stopped)))
    # A proof search needs a PV from the GUI root.
    bare = "9/9/9/9/9/9/9/9/4k4 b B3G4S2L2P2rbg4n2l16p 1"
    e.send("position sfen "+bare+"\ngo mate infinite")
    tick = e.until("info time ", 30)
    next_tick = e.until("info time ", 30)
    assert notice not in tick and "\n" not in next_tick
    assert " pv " in next_tick and next_tick.split(" pv ")[1].split()[0][0] in "BGSPL", next_tick
    e.send("stop")
    stopped = e.until("checkmate", 5)
    assert stopped.endswith("checkmate timeout")
    check_output("\n".join((tick, next_tick, stopped)))
    e.set("OPTIMAL_MODE", "false")
    assert notice in e.solve(silver+" moves S*1c")
    # Both a drop and a board block cost two physical moves with the
    # capture, though the ordinary optimal line counts neither move.
    for fen, reply in (("7lk/9/7GR/9/9/9/9/9/9 w p 1", "P*1b"),
                       ("7sk/9/7GR/9/9/9/9/9/9 w - 1", "2a1b")):
        assert "2手" in e.solve(fen, reply+" 1c1b+")
        e.set("OPTIMAL_MODE", "true")
        assert "すでに詰んで" in e.solve(fen, "")
        e.set("OPTIMAL_MODE", "false")
    assert "不詰です" in e.solve("9/9/9/9/4k4/9/9/9/9 b - 1", "nomate")
    def full(fen):
        e.set("COMPLETE_MODE", "true")
        msg = e.solve(fen)
        e.set("COMPLETE_MODE", "false")
        assert "手以内の詰み" not in msg and "擬最善" not in msg
        return re.sub(r"(time|nps) [0-9]+", r"\1", msg)

    e.set("OPTIMAL_LIMIT", 1)
    # Both wings mate. The previous move can be asymmetric. A remote
    # pawn breaks board symmetry and makes the other gold a real dual.
    mirror = "4k4/9/4B4/9/9/9/9/9/9 b 2G 1"
    approach = "9/3k5/4B4/9/9/9/9/9/9 w 2G 1 moves 6b5a"
    for pos in (mirror, approach):
        msg = full(pos)
        assert "結果は完全作" in msg and "余詰　" not in msg
        assert msg.count("左右対称着手　1手目") == 1 and "小キズ" not in msg
        assert "▲４二金打" in msg and "▲６二金打" in msg
    msg = full("4k4/9/4B4/9/9/9/9/8p/9 b 2G 1")
    assert "左右対称着手" not in msg and "余詰　1手目" in msg
    # Reflecting a certified placement or promotion choice also counts.
    msg = full("4k4/9/4G4/9/9/9/9/9/9 b R 1")
    assert msg.count("左右対称着手　1手目") == 3 and "最終手余詰あり" in msg
    msg = full("4k4/9/3R1R3/9/9/9/9/9/9 b - 1")
    assert msg.count("左右対称着手　1手目") == 2 and "成生非限定　1手目" in msg
    assert "▲５三飛成(43) ／ ▲５三飛成(63)" in msg
    assert "余詰　1手目" not in msg and "余詰　3手目" in msg
    verified = {}
    for fen, verdict, feature in ((silver, "不完全作", "成生非限定"),
                                  (hope, "完全作", "希望限定"),
                                  (hope_reply, "完全作", "変同")):
        msg = verified[fen] = full(fen)
        assert "結果は"+verdict in msg and feature in msg, msg
        assert msg == full(fen)
    # The standalone proof follows 2a2b, but another legal reply 2a1a
    # returns to the initial board and hands. Checking just the PV
    # would wrongly report mate. Change the prefix without restarting.
    fresh = "7k1/7R1/9/9/9/9/9/9/9 w RB4G2S 4"
    loop = "8k/7R1/9/9/9/9/9/9/9 b RB4G2S 1 moves 2b1b 1a2a 1b2b"
    advance = "8k/9/9/9/9/9/9/9/9 b 2RB4G2S 1 moves R*1b"
    assert found in e.solve(fresh)
    msg = e.solve(loop, "nomate")
    assert notice in msg and " pv 2a1a" in msg and found not in msg
    msg = e.solve(advance)
    assert notice in msg and found in msg
    assert full(hope_reply) == verified[hope_reply]
    # An extra pawn enables an evasion on a board which was mated.
    # A remembered check can be used only after regenerating every reply.
    e.solve("7lk/9/7GR/9/9/9/9/9/9 w - 1", "")
    e.solve("7lk/9/7GR/9/9/9/9/9/9 w p 1", "P*1b 1c1b+")
    # Advance one check in the same game, then solve the identical
    # position from scratch. Verify that proof reuse respects history.
    origin = "8k/9/9/9/9/9/9/9/9 b B2GSNLP2rb2g3s3n3l17p 1"
    e.send("usinewgame")
    first = e.solve(origin).splitlines()[-1].split()[1]
    after = origin+" moves "+first
    warm = e.solve(after)
    e.send("usinewgame")
    fresh = e.solve(after)
    def visits(msg):
        return int(re.findall(r" nodes (\d+)", msg)[-1])
    assert notice in warm and notice in fresh and visits(warm) < visits(fresh)
    # A new game, or a full verification in between, must not
    # inherit a strategy from an earlier search.
    e.send("usinewgame")
    assert found in e.solve(z99)
    child = z99+" moves 7a8a"
    resumed = e.solve(child)
    e.send("usinewgame")
    direct = e.solve(child)
    assert notice in resumed and notice in direct and found in direct
    assert visits(resumed) < visits(direct)
    assert "完全作" in full(hope_reply)
    assert visits(e.solve(child)) == visits(direct)
    # A smoke problem with many hands on the same board. Rebuilding
    # the exact-hand graph took more space than the proof itself.
    smoke = "2+P1+bn+P2/L1+P4r1/Sg1+PS1PPk/SNp1P4/+l+Pg2N+P1P/1+p4+P+B1/P6NG/1PPPLPL2/R4GS2 b - 1"
    assert found in e.solve(smoke+" moves 1e1d")
    # Start the exchange search with either side to move and no saved
    # strategy. An unsuccessful checking move must still yield an escape.
    exchange = "2+pS1S3/1PP+lP+nP1p/P4+Rn+PP/N+p+p4+P+B/1+B+P5+P/1+P2NL3/2S2Sg+P+P/2g+l1+P3/1+rLG1G1k1 b - 1"
    for path in ("4i3i", "4i3i 2i1i"):
        e.send("usinewgame")
        reply = e.solve(exchange+" moves "+path)
        assert notice in reply and found in reply and visits(reply) < 3_000_000
    failed = "1+P4sSk/+nL2P1+P1+p/PP1P+PN+lPs/B4P1+P+p/+p+l+P1B1L+R1/+p+ns6/1+P+p+p5/NGGg5/+R2G5 b - 1"
    # Both silvers and a promoted pawn can take the checker. All three were
    # replayed separately with the whole prefix and a legal move oracle.
    escaped = e.solve(failed+" moves 3b2b", "nomate")
    assert re.search(r" pv (?:3a2b|1c2b|1b2b)$", escaped, re.M), escaped
    # Try close and distant checks on each wing and ensure that
    # the reported line starts with an actual reply on that board.
    for base, files in (("4k4/9/9/9/9/9/9/9/9 b 2RBG 1", "37"),
                        ("9/9/9/9/9/9/4k4/9/9 b 2RB2G 1", "19")):
        lines = []
        for x in files:
            e.send("usinewgame")
            lines.append(e.solve(base+" moves B*"+x+"c"))
        assert all(found in line for line in lines)
        assert all(line.splitlines()[-1].split()[1].startswith("5") for line in lines)
    for bishop_row, reply in (("6B2", "5a6a"), ("2B6", "5a4a")):
        msg = e.solve(f"4k4/9/{bishop_row}/9/9/9/9/9/9 w - 1", "nomate")
        assert " pv "+reply in msg
    # On the central file, take only one of each reflected pair of
    # checking drops, including during the initial mate search.
    centre = "9/9/9/9/4k4/9/9/9/9 b B4G3S9P2rbs4n4l9p 1"
    e.send("position sfen "+centre+"\ngo mate infinite")
    for _ in range(4):
        tick = e.until("info time ", 30)
        update = tick.splitlines()[-1]
        depth, peak = re.search(r" depth (\d+) seldepth (\d+) ", update).groups()
        assert int(depth) <= int(peak), tick
        first = update.split(" pv ")[1].split()[0]
        assert first[1] == "*" and first[2] in "12345", tick
    e.send("stop")
    assert e.until("checkmate", 5).endswith("checkmate timeout")
    # An interrupted proof must not influence the following query.
    assert full(hope_reply) == verified[hope_reply]
    e.set("OPTIMAL_LIMIT", 17)
    msg = e.solve(bare+" moves S*4h 5i4h B*9c P*5g")
    assert notice in msg and found in msg
    e.set("OPTIMAL_MODE", "true")
    # A long first proof can hide a much shorter mate. Check both turns
    # with the same prefix and the material tiebreak in a 31-ply window.
    e.set("OPTIMAL_LIMIT", 31)
    # The final board is symmetric. Each of these histories rules out
    # exactly one of the two mirrored three-ply mates by repetition.
    for fen, check in (
            ("9/4k4/5+B3/3R1R3/9/9/9/9/9 w - 1 moves 5b4a 4c5d 4a5b", "5d6c"),
            ("9/4k4/3+B5/3R1R3/9/9/9/9/9 w - 1 moves 5b6a 6c5d 6a5b", "5d4c")):
        msg = e.solve(fen)
        assert notice in msg and "（最善手順）　3手" in msg and "\ncheckmate "+check+" " in msg
    # Mirrored defences are still both needed when listing ties.
    msg = e.solve("4k4/9/4R4/9/9/9/9/9/9 w 2G 1")
    assert "（最善手順）　4手" in msg
    assert {msg.splitlines()[-1].split()[1]} | tied_replies(msg, "4k4/9/4R4/9/9/9/9/9/9 w 2G 1")[1] == {"5a4b", "5a6b"}
    branch = bare+" moves S*4h 5i4h B*9c P*5g S*3i 4h4g S*4h 4g3f G*4f"
    for suffix, plies in (("", 16), (" 3f4f", 13)):
        msg = e.solve(branch+suffix)
        assert notice in msg
        assert f"（最善手順）　{plies}手、駒余り" in msg, msg
        assert len(msg.splitlines()[-1].split()) == plies+1, msg
    # In a fresh diagram, the two best replies may be king flights or
    # different interpositions. Either can be chosen for the main line.
    for fen, plies, replies in (
            ("9/9/9/9/9/9/8k/9/9 b 3G3SN2r2bgs3n4l18p 1", 13, {"1g1f", "1g2f"}),
            ("7k1/9/9/9/9/9/9/9/9 b R4Gr2b4s4n4l18p 1", 9, {"S*2b", "B*2b"})):
        msg = e.solve(fen)
        assert notice not in msg and f"（最善手順）　{plies}手、駒余らず" in msg, msg
        assert {msg.splitlines()[-1].split()[2]} | tied_replies(msg, fen)[2] == replies, msg
    e.set("OPTIMAL_LIMIT", 17)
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
    assert confirmed not in interrupted and provisional not in interrupted and verifying not in interrupted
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


if __name__ == "__main__":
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
