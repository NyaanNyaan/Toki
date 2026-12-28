"""Read Toki's Japanese move comments independently for USI replay tests."""
import re

names = dict(zip("PLNSGBRK", "歩香桂銀金角飛玉"))
names.update(dict(zip(("+P", "+L", "+N", "+S", "+B", "+R"),
                      ("と", "成香", "成桂", "成銀", "馬", "龍"))))
pieces = {v: k for k, v in names.items()}
digits = str.maketrans("１２３４５６７８９一二三四五六七八九", "123456789abcdefghi")


def reaches(board, start, end):
    """Check geometrical movement, including sliding obstructions."""
    p = board[start]
    dx = ord(end[0])-ord(start[0])
    dy = ord(end[1])-ord(start[1])
    a, b = abs(dx), abs(dy)
    forward = dy if p.islower() else -dy
    p = p.upper()
    if p == "P":
        return not a and forward == 1
    if p == "N":
        return a == 1 and forward == 2
    if p == "S":
        return a <= 1 and (forward == 1 or (forward == -1 and a == 1))
    if p in ("G", "+P", "+L", "+N", "+S"):
        return max(a, b) == 1 and (not a or forward != -1)
    if p in ("K", "+B", "+R") and max(a, b) == 1:
        return True
    if (p == "L" and not a and forward > 0 or p.endswith("B") and a == b or
            p.endswith("R") and not min(a, b)):
        n = max(a, b)
        return n and all(chr(ord(start[0])+i*dx//n)+chr(ord(start[1])+i*dy//n) not in board
                         for i in range(1, n))
    return False


class Position:
    def __init__(self, fen, moves=()):
        rows, side, _, _, *more = fen.split()
        self.black = side == "b"
        self.board = {}
        for rank, row in zip("abcdefghi", rows.split("/")):
            file = 9
            for p in re.findall(r"[1-9]|\+?[a-zA-Z]", row):
                if p.isdigit():
                    file -= int(p)
                else:
                    self.board[str(file)+rank] = p
                    file -= 1
            assert file == 0, row
        for m in [*more[1:], *moves]:
            self.play(m)

    def play(self, m):
        if m[1] == "*":
            p = m[0] if self.black else m[0].lower()
        else:
            p = self.board.pop(m[:2])
        assert p.isupper() == self.black, (m, p)
        self.board[m[2:4]] = ("+" if m.endswith("+") else "")+p
        self.black = not self.black

    def usi(self, text):
        m = re.fullmatch(r"([▲△])([１-９][一二三四五六七八九])(成?.)(不成|成|打|合)?(?:\(([1-9])([1-9])\))?", text)
        assert m and (m[1] == "▲") == self.black, text
        end = m[2].translate(digits)
        p = pieces[m[3]]
        if m[4] in ("合", "打"):
            assert m[4] == ("打" if self.black else "合") and end not in self.board, text
            return p+"*"+end
        sources = [src for src, piece in self.board.items()
                   if piece == (p if self.black else p.lower()) and reaches(self.board, src, end)]
        if m[5]:
            given = m[5]+"abcdefghi"[int(m[6])-1]
            assert given in sources and len(sources) > 1, (text, sources)
        else:
            assert len(sources) == 1, (text, sources)
            given = sources[0]
        zone = "abc" if self.black else "ghi"
        can_promote = p in "PLNSBR" and (end[1] in zone or given[1] in zone)
        assert bool(m[4]) == can_promote, (text, given)
        return given+end+("+" if m[4] == "成" else "")

    def read(self, moves):
        line = []
        for name in moves.split():
            move = self.usi(name)
            line.append(move)
            self.play(move)
        return line


def alternatives(fen, text):
    pv = text.splitlines()[-1].split()[1:]
    for ply, move, rest in re.findall(r"^info string 余詰　(\d+)手目 \S+ ／ (\S+)(.*)$", text, re.M):
        i = int(ply)
        pos = Position(fen, pv[:i-1])
        usi = pos.usi(move)
        line = re.search(r"(?:手順例|別順) (.+)$", rest)
        sample = pos.read(line[1]) if line else []
        assert not sample or sample[0] == usi, (move, sample)
        yield i, usi, sample
