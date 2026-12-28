"""Slow regression. Usage: python3 tests/dual.py path/to/toki utf-8 64 2048"""
import re
import sys

from usi import Session
from kifu import alternatives


# v0.1.0 reached ply 4095 when reproving 5d5e with a new prefix table.
# With a smaller table, 4h4g can also lead to a deep chase. S*5f refutes it.
fen = "9/4n4/2S2p3/4G4/2Pk5/1K1n2Gs1/9/5+B3/5+R3 b 2Nrb2g2s4l16p 1"
main = "4h3h L*4g 3h4g B*5f 5d5e 6e5e 4g3g 2f3g N*6g 5f6g+ L*5g 5e6e 4i4e 6g4e N*7g"


def engine(mb, **options):
    e = Session()
    try:
        e.send("usi")
        e.until("usiok")
        e.set("USI_Hash", mb)
        e.set("COMPLETE_MODE", "true")
        for name, value in options.items():
            e.set(name, value)
        e.send("isready")
        e.until("readyok")
        e.send("usinewgame")
        return e
    except BaseException:
        e.close()
        raise


def check(mb):
    e = engine(mb)
    try:
        text = e.solve(fen, main, seconds=600)
        assert "（最善手順）　15手、駒余らず" in text and "結果は不完全作" in text, text
        assert "完了していません" not in text and "最終手余詰なし" in text, text
        duals = list(alternatives(fen, text))
        assert len(duals) == 1 and duals[0][:2] == (1, "5d5e"), text
        path = " ".join(duals[0][2])
        assert "手順例 ▲５五金 " in text and path.startswith("5d5e "), text
        # An example can differ between hash sizes. Replay the actual
        # moves, including the original position and its repetition rule.
        e.set("COMPLETE_MODE", "false")
        e.set("OPTIMAL_MODE", "false")
        terminal = e.solve(fen+" moves "+path, "")
        assert "すでに詰んでいます" in terminal, terminal
        print(mb, re.findall(r"info time \d+ nodes \d+", text)[-1], duals[0], flush=True)
    finally:
        e.close()


def quota():
    # The 19-ply mate has many tied defences. Ignore OPTIMAL_LIMIT,
    # and do not count the reflected first knight drop as a dual.
    position = "9/9/9/9/9/9/4k4/9/9 b B3G3SNP2rbgs3n4l17p 1"
    e = engine(128, OPTIMAL_LIMIT=1, DUAL_LIMIT=6)
    try:
        text = e.solve(position, seconds=1800)
        assert "（最善手順）　19手、駒余らず" in text and "結果は不完全作" in text, text
        assert "左右対称着手　1手目" in text and "余詰を指定の6件" in text, text
        lines = list(alternatives(position, text))
        assert len(lines) == len({(i, m) for i, m, _ in lines}) == 6, text
        # Choosing a different tied defence changes which checks are
        # duals. Prove each reported check against all replies with the
        # actual prefix, then replay its displayed line to checkmate.
        pv = text.splitlines()[-1].split()[1:]
        assert len(pv) == 19 and pv[0] in {"N*4i", "N*6i"}, text
        e.set("COMPLETE_MODE", "false")
        e.set("OPTIMAL_MODE", "false")
        for i, move, path in lines:
            assert 1 < i < len(pv) and i % 2 == 1 and move != pv[i-1], text
            assert path and path[0] == move, text
            start = position+" moves "+" ".join(pv[:i-1])+" "
            reply = e.solve(start+move)
            assert not reply.endswith((" nomate", " timeout", " notimplemented")), reply
            terminal = e.solve(start+" ".join(path), "")
            assert "すでに詰んでいます" in terminal, terminal
        print("DUAL_LIMIT=6", re.findall(r"info time \d+ nodes \d+", text)[-1], flush=True)
    finally:
        e.close()


if __name__ == "__main__":
    for size in sys.argv[3:] or ["64"]:
        check(int(size))
    quota()
