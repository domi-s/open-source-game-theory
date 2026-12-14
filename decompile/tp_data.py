"""
Turn labels.csv into the input files Transformer Programs reads (tp/src/run.py --dataset osgt).

Programs are rewritten into short prefix tokens. Brackets and the budget `k` are dropped:
every node has a fixed number of children, so prefix order alone is unambiguous.

    .search k (.plays .opp (.const Action.D) Action.D) (.const Action.C) (.const Action.D)
 -> search plays opp D =D C D

    search  = .search k        plays = .plays        opp = .opp
    C / D   = .const Action.C / .const Action.D      (a bot that always plays it)
    =C / =D = the action a `.plays` guard asks about

--depth tags each token with its nesting depth: search@0 plays@1 opp@2 D@2 =D@1 C@1 D@1

Label = the move that pays best (C or D). Splits: train / val / test from programs up to
--train-max-size, and long.tsv with the bigger ones (to test the decompiled program).

    python tp_data.py labels.csv --out osgt_data
"""
import argparse, os
import pandas as pd
from bots import parse


def to_tokens(t, depth=None):
    """Prefix tokens. With depth=0, each token is tagged with how deeply nested it is,
    e.g. `search@0 plays@1 opp@2 ...`, so the model is given the tree instead of
    having to work it out."""
    def tag(x, k):
        return x if depth is None else f"{x}@{k}"
    k = depth or 0
    nxt = None if depth is None else k + 1
    kind = t[0]
    if kind == "const":
        return [tag(t[1], k)]
    if kind in ("opp", "self"):
        return [tag(kind, k)]
    if kind == "search":
        return [tag("search", k)] + to_tokens(t[1], nxt) + to_tokens(t[2], nxt) + to_tokens(t[3], nxt)
    if kind == "plays":
        return [tag("plays", k)] + to_tokens(t[1], nxt) + to_tokens(t[2], nxt) + [tag("=" + t[3], k)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("labels")
    ap.add_argument("--out", default="osgt_data")
    ap.add_argument("--train-max-size", type=int, default=13)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--max-train", type=int, default=0, help="cap on training rows (0 = all)")
    ap.add_argument("--depth", action="store_true",
                    help="tag each token with its nesting depth (search@0 plays@1 ...)")
    a = ap.parse_args()

    g = pd.read_csv(a.labels)
    g = g[g["best"] != "tie"].drop_duplicates("program")
    g = g.assign(toks=g["program"].map(lambda p: " ".join(to_tokens(parse(p), 0 if a.depth else None))))
    small = g[g["size"] <= a.train_max_size].sample(frac=1, random_state=a.seed)
    long_ = g[g["size"] > a.train_max_size]
    n = len(small)
    test, val, train = small.iloc[:n // 10], small.iloc[n // 10:n // 5], small.iloc[n // 5:]
    # the 3 one-token bots always go to training, so every token is seen at least once
    train = pd.concat([test[test["size"] == 1], val[val["size"] == 1], train])
    test, val = test[test["size"] > 1], val[val["size"] > 1]
    if a.max_train:
        train = train.iloc[:a.max_train]
    os.makedirs(a.out, exist_ok=True)
    for name, d in [("train", train), ("val", val), ("test", test), ("long", long_)]:
        d[["toks", "best"]].to_csv(os.path.join(a.out, f"{name}.tsv"), sep="\t",
                                   header=False, index=False)
        print(f"{name}: {len(d)} programs, longest {d['toks'].str.split().map(len).max()} tokens")


if __name__ == "__main__":
    main()
