"""
Run the DECOMPILED Transformer Program (plain Python, no neural net) on held-out bots.

    python check_program.py tp/output/osgt_l3 --data osgt_data

It loads <run>/osgt.py, calls its run(tokens) on every program in test.tsv and long.tsv,
reads the answer at the final "?" token, and compares it with the move that pays best.
`long` holds programs bigger than any seen in training: if the decompiled program still
scores well there, it found a real rule, not a lookup table.

Note: the learned position rules only cover lengths seen in training, so `long` may fail
for that reason alone. Compare with the GPT-2 student's long-set score.
"""
import argparse, os, re
from collections import Counter


def load_program(run_dir):
    path = os.path.join(run_dir, "osgt.py")
    src = open(path).read()
    src = src[:src.rfind("\nprint(")]                       # drop the example call at the end
    weights = os.path.abspath(os.path.join(run_dir, "osgt_weights.csv"))
    src = re.sub(r'"[^"]*osgt_weights\.csv"', lambda _: repr(weights), src)
    env = {}
    exec(compile(src, path, "exec"), env)
    return env["run"]


def score(run, path, limit):
    right, n, wrong, unseen = 0, 0, Counter(), 0
    with open(path) as f:
        for line in f:
            toks, y = line.rstrip("\n").split("\t")
            try:
                pred = run(["<s>"] + toks.split() + ["?"])[-1]
            except KeyError:
                # a token never seen in training (e.g. a deeper `@4` depth tag): the
                # program has no rule for it, so count it as wrong
                unseen += 1
                pred = None
            right += pred == y
            n += 1
            if pred != y:
                wrong[len(toks.split())] += 1
            if limit and n >= limit:
                break
    return right / n, n, wrong, unseen


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run_dir")
    ap.add_argument("--data", default="osgt_data")
    ap.add_argument("--limit", type=int, default=2000, help="programs per split (0 = all)")
    a = ap.parse_args()
    run = load_program(a.run_dir)
    for split in ("test", "long"):
        p = os.path.join(a.data, f"{split}.tsv")
        if os.path.exists(p):
            acc, n, wrong, unseen = score(run, p, a.limit)
            print(f"{split}: decompiled program agrees with 'pays best' on {acc:.3f} of {n}")
            if unseen:
                print(f"   {unseen} of these contain tokens never seen in training (counted wrong)")
            if wrong:
                print(f"   mistakes by program length (tokens): {dict(sorted(wrong.items()))}")


if __name__ == "__main__":
    main()
