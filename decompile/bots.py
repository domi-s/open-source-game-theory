"""
Bots in the small grammar, a Python copy of the Lean evaluator, and "pays best" labels.

Grammar (the fragment your programs.tsv uses):

    Prog    ::= .const Action.C | .const Action.D | .opp
              | .search k Formula Prog Prog
    Formula ::= .plays Prog Prog Action.C | .plays Prog Prog Action.D

Evaluator: a line-by-line copy of `eval` in engine/PrisonersDilemma/Dynamics.lean
(const / opp / search, with `subst` from Program.lean), with ONE swap:

    Lean:   .search k φ p q  runs p  iff  proofSearch k (φ.subst me opp)
    here:   .search k φ p q  runs p  iff  φ.subst me opp is TRUE (checked by running it)

For this grammar the two agree whenever k is big enough: every guard is a claim about a
closed, finite run (no `.self`, so no Löb loops), and S can prove or refute such a claim
by writing the run down. If you add `.self`, this swap is no longer safe and the labels
must come from the Lean engine (`outcomeG`) instead.

"Pays best" label for a bot B: pretend I am the constant bot `.const a`, run B against
me, and take my payoff. Do it for a = C and a = D:

    r_C = u(C, B vs .const C)      r_D = u(D, B vs .const D)      best = argmax

Usage:
    python bots.py make   --max-size 17 --per-size 3000 --out labels.csv
    python bots.py label  programs.tsv --out labels.csv     # label your own list
    python bots.py show   ".search k (.plays .opp .opp Action.C) (.const Action.C) (.const Action.D)"
"""
import argparse, csv, itertools, random, re, sys
from functools import lru_cache

# ------------------------------------------------------------------ terms
# Prog:    ("const", "C") | ("opp",) | ("self",) | ("search", phi, p, q)
# Formula: ("plays", p, q, "C")
C, D = "C", "D"
OPP = ("opp",)
CONST = {C: ("const", C), D: ("const", D)}

TOKEN_RE = re.compile(r"\(|\)|[^\s()]+")


def parse(text):
    """Parse the printed form, e.g. `.search k (.plays .opp (.const Action.D) Action.D) ...`."""
    toks, pos = TOKEN_RE.findall(text), 0

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def action():
        t = take()
        if t not in ("Action.C", "Action.D"):
            raise ValueError(f"expected an action, got {t!r}")
        return t[-1]

    def prog():
        t = take()
        if t == "(":
            p = prog()
            if take() != ")":
                raise ValueError("expected ')'")
            return p
        if t == ".const":
            return ("const", action())
        if t == ".opp":
            return OPP
        if t == ".self":
            return ("self",)
        if t == ".search":
            take()                       # the budget (`k`): assumed big enough
            return ("search", formula(), prog(), prog())
        raise ValueError(f"unknown program token {t!r}")

    def formula():
        t = take()
        if t == "(":
            f = formula()
            if take() != ")":
                raise ValueError("expected ')'")
            return f
        if t == ".plays":
            return ("plays", prog(), prog(), action())
        raise ValueError(f"unknown formula token {t!r}")

    p = prog()
    if pos != len(toks):
        raise ValueError("trailing tokens")
    return p


def show(t, top=True):
    """Print in the same style as your programs.tsv."""
    tag = t[0]
    if tag == "const":
        s = f".const Action.{t[1]}"
    elif tag in ("opp", "self"):
        return "." + tag
    elif tag == "search":
        s = f".search k {show(t[1], False)} {show(t[2], False)} {show(t[3], False)}"
    elif tag == "plays":
        s = f".plays {show(t[1], False)} {show(t[2], False)} Action.{t[3]}"
    return s if top else f"({s})"


def size(t):
    """Prog.size from Program.lean, with numCost(k) = 1 (matches the size column)."""
    tag = t[0]
    if tag in ("const", "opp", "self"):
        return 1
    if tag == "search":
        return 1 + size(t[1]) + size(t[2]) + size(t[3]) + 1
    if tag == "plays":
        return size(t[1]) + size(t[2]) + 1


def subst(t, me, opp):
    """Prog.subst / Formula.subst: replace .self and .opp (one-shot, not recursive)."""
    tag = t[0]
    if tag == "const":
        return t
    if tag == "self":
        return me
    if tag == "opp":
        return opp
    if tag == "search":
        return ("search", subst(t[1], me, opp), subst(t[2], me, opp), subst(t[3], me, opp))
    if tag == "plays":
        return ("plays", subst(t[1], me, opp), subst(t[2], me, opp), t[3])


# ------------------------------------------------------------------ evaluator
@lru_cache(maxsize=None)
def ev(fuel, me, opp, body):
    """`eval` from Dynamics.lean. Returns "C", "D", or None (out of fuel)."""
    if fuel == 0:
        return None
    n = fuel - 1
    tag = body[0]
    if tag == "const":
        return body[1]
    if tag == "self":
        return ev(n, me, opp, me)
    if tag == "opp":
        return ev(n, me, opp, opp)
    if tag == "search":
        g = holds(n, subst(body[1], me, opp))
        if g is None:
            return None
        return ev(n, me, opp, body[2] if g else body[3])
    raise ValueError(tag)


def holds(fuel, phi):
    """Truth of a closed `.plays p q a`: does p, playing against q, play a?"""
    _, p, q, a = phi
    r = play(fuel, p, q)
    return None if r is None else r == a


def play(fuel, me, opp):
    return ev(fuel, me, opp, me)


# ------------------------------------------------------------------ labels
PAYOFF = {(C, C): 3, (C, D): 0, (D, C): 5, (D, D): 1}   # my payoff for (mine, theirs)
FUEL = 200


def label(bot, payoff=PAYOFF, fuel=FUEL):
    """What the bot does against .const C and .const D, and my payoff for each."""
    b_C = play(fuel, bot, CONST[C])
    b_D = play(fuel, bot, CONST[D])
    if b_C is None or b_D is None:
        return None
    r_C, r_D = payoff[(C, b_C)], payoff[(D, b_D)]
    return {"vs_C": b_C, "vs_D": b_D, "r_C": r_C, "r_D": r_D,
            "best": C if r_C > r_D else D if r_D > r_C else "tie"}


# ------------------------------------------------------------------ generator
def by_size(max_size):
    """All programs and formulas of each size, built bottom-up."""
    progs = {1: [CONST[C], CONST[D], OPP]}
    forms = {}
    for s in range(2, max_size + 1):
        forms[s] = [("plays", p, q, a)
                    for sp in range(1, s - 1) for p in progs.get(sp, [])
                    for q in progs.get(s - 1 - sp, []) for a in (C, D)]
        out = []
        for sf in range(3, s - 3):                          # search = 2 + f + p + q
            for sp in range(1, s - 2 - sf):
                sq = s - 2 - sf - sp
                for f in forms.get(sf, []):
                    for p in progs.get(sp, []):
                        for q in progs.get(sq, []):
                            out.append(("search", f, p, q))
        progs[s] = out
        print(f"size {s}: {len(out)} programs", file=sys.stderr)
        if len(out) > 2_000_000:
            print("  (stopping: too many to list; raise per-size sampling instead)",
                  file=sys.stderr)
            break
    return progs


def sample_prog(s, rng, memo={}):
    """Uniformly random program of exactly size s (counts-based sampling)."""
    def cnt_p(n):
        if ("p", n) in memo:
            return memo[("p", n)]
        if n == 1:
            r = 3
        else:
            r = sum(cnt_f(sf) * cnt_p(sp) * cnt_p(n - 2 - sf - sp)
                    for sf in range(3, n - 3) for sp in range(1, n - 2 - sf))
        memo[("p", n)] = r
        return r

    def cnt_f(n):
        if ("f", n) in memo:
            return memo[("f", n)]
        r = 2 * sum(cnt_p(sp) * cnt_p(n - 1 - sp) for sp in range(1, n - 1))
        memo[("f", n)] = r
        return r

    def pick(weights):
        x = rng.randrange(sum(w for w, _ in weights))
        for w, v in weights:
            if x < w:
                return v
            x -= w

    def gp(n):
        if n == 1:
            return rng.choice([CONST[C], CONST[D], OPP])
        sf, sp = pick([(cnt_f(sf) * cnt_p(sp) * cnt_p(n - 2 - sf - sp), (sf, sp))
                       for sf in range(3, n - 3) for sp in range(1, n - 2 - sf)])
        return ("search", gf(sf), gp(sp), gp(n - 2 - sf - sp))

    def gf(n):
        sp = pick([(cnt_p(sp) * cnt_p(n - 1 - sp), sp) for sp in range(1, n - 1)])
        return ("plays", gp(sp), gp(n - 1 - sp), rng.choice([C, D]))

    if cnt_p(s) == 0:
        return None
    return gp(s)


def make(max_size, per_size, seed):
    """Every program up to the size where that is cheap, then a random sample per size."""
    rng = random.Random(seed)
    seen, rows = set(), []
    for s in range(1, max_size + 1):
        progs = []
        for _ in range(per_size * 4):
            p = sample_prog(s, rng)
            if p is None:
                break
            if p not in seen:
                seen.add(p)
                progs.append(p)
            if len(progs) >= per_size:
                break
        rows += progs
    return rows


def write(rows, out):
    n, skipped = 0, 0
    with open(out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["program", "size", "vs_C", "vs_D", "r_C", "r_D", "best"])
        for p in rows:
            lab = label(p)
            if lab is None:
                skipped += 1
                continue
            w.writerow([show(p), size(p), lab["vs_C"], lab["vs_D"],
                        lab["r_C"], lab["r_D"], lab["best"]])
            n += 1
    print(f"wrote {n} programs to {out} ({skipped} skipped: ran out of fuel)")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make")
    m.add_argument("--max-size", type=int, default=17)
    m.add_argument("--per-size", type=int, default=3000)
    m.add_argument("--seed", type=int, default=0)
    m.add_argument("--out", default="labels.csv")
    l = sub.add_parser("label")
    l.add_argument("programs")
    l.add_argument("--out", default="labels.csv")
    s = sub.add_parser("show")
    s.add_argument("program")
    a = ap.parse_args()

    if a.cmd == "make":
        write(make(a.max_size, a.per_size, a.seed), a.out)
    elif a.cmd == "label":
        rows, bad = [], 0
        with open(a.programs, encoding="utf-8") as f:
            for line in f:
                parts = [x.strip() for x in line.rstrip("\n").split("\t") if x.strip()]
                text = [x for x in parts if not x.isdigit()]
                if not text or text[0].lower() in ("program", "programs"):
                    continue
                try:
                    rows.append(parse(max(text, key=len)))
                except ValueError:
                    bad += 1
        if bad:
            print(f"{bad} lines could not be parsed (outside the grammar) and were skipped")
        write(list(dict.fromkeys(rows)), a.out)
    else:
        p = parse(a.program)
        print(show(p), "| size", size(p), "|", label(p))


if __name__ == "__main__":
    main()
