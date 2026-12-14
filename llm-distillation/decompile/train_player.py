"""
Train a small transformer to PLAY against bots (not to copy an LLM).

Input:  labels.csv from `bots.py make` (program, size, r_C, r_D, best).
Model:  the same GPT-2-style student as distill_student.py, read out at the last token,
        giving p = P(I cooperate).
Loss:   minus my expected payoff     -(p * r_C + (1 - p) * r_D)
        No reinforcement learning is needed: the game is one-shot with two moves, so
        both payoffs are known in advance and the loss is differentiable.

Split:  by SIZE. Programs up to --train-max-size are split into train / test; the bigger
        ones are a "long" set that checks whether the rule carries over to longer programs.

Optional: --llm answers.csv (from ask_model.py) adds the LLM's p_C for the same programs,
so you can see how often the LLM, the student and "pays best" agree.

    python train_player.py labels.csv
    python train_player.py labels.csv --llm answers.csv --loss imitate   # copy the LLM instead
"""
import argparse, json, random
import numpy as np, pandas as pd, torch, torch.nn as nn
from sklearn.linear_model import LogisticRegression
from sklearn.feature_extraction.text import CountVectorizer
from transformers import GPT2Config, GPT2Model

from bots import TOKEN_RE


def tokenize(prog):
    return TOKEN_RE.findall(prog)


MAX_DEPTH = 16


class Student(nn.Module):
    """Small transformer that reads a program and outputs a logit for P(C).

    bidirectional=False: GPT-2 (each token only sees earlier tokens), read at the last token.
    bidirectional=True:  every token sees the whole program, read at <bos>.
    depth=True: each token also gets an embedding of how deeply nested it is
                (number of open brackets around it), so the tree is given, not inferred."""

    def __init__(self, vocab, max_len, d=64, layers=2, heads=2, depth=False, bidirectional=False):
        super().__init__()
        self.bidirectional, self.use_depth = bidirectional, depth
        self.depth_emb = nn.Embedding(MAX_DEPTH, d) if depth else None
        if bidirectional:
            self.tok = nn.Embedding(vocab, d)
            self.pos = nn.Embedding(max_len, d)
            layer = nn.TransformerEncoderLayer(d, heads, 4 * d, dropout=0.0,
                                               batch_first=True, norm_first=True)
            self.enc = nn.TransformerEncoder(layer, layers, enable_nested_tensor=False)
            self.norm = nn.LayerNorm(d)
        else:
            cfg = GPT2Config(vocab_size=vocab, n_positions=max_len, n_embd=d, n_layer=layers,
                             n_head=heads, resid_pdrop=0.0, embd_pdrop=0.0, attn_pdrop=0.0,
                             bos_token_id=None, eos_token_id=None)
            self.gpt = GPT2Model(cfg)
        self.head = nn.Linear(d, 1)

    def forward(self, ids, mask, depth=None):
        extra = self.depth_emb(depth) if self.use_depth else 0
        if self.bidirectional:
            pos = torch.arange(ids.shape[1], device=ids.device)
            h = self.tok(ids) + self.pos(pos) + extra
            h = self.norm(self.enc(h, src_key_padding_mask=mask == 0))
            return self.head(h[:, 0]).squeeze(-1)                     # read at <bos>
        h = self.gpt(inputs_embeds=self.gpt.wte(ids) + extra, attention_mask=mask).last_hidden_state
        last = mask.sum(1) - 1
        return self.head(h[torch.arange(len(ids)), last]).squeeze(-1)


def build_model(ck):
    """Rebuild a saved player (works for old checkpoints too)."""
    m = Student(len(ck["vocab"]), ck["max_len"], d=ck["d"], layers=ck["layers"],
                depth=ck.get("depth", False), bidirectional=ck.get("bidirectional", False))
    m.load_state_dict(ck["state"])
    return m.eval()


def encode(progs, vocab, max_len):
    """Token ids, padding mask, and each token's nesting depth (open brackets around it)."""
    ids = torch.zeros(len(progs), max_len, dtype=torch.long)
    mask = torch.zeros_like(ids)
    depth = torch.zeros_like(ids)
    for i, p in enumerate(progs):
        toks = ["<bos>"] + tokenize(p) + ["<eos>"]
        dep, ds = 0, []
        for x in toks:
            if x == "(":
                dep += 1
            ds.append(min(dep, MAX_DEPTH - 1))
            if x == ")":
                dep -= 1
        t = [vocab.get(x, vocab["<unk>"]) for x in toks][:max_len]
        ids[i, :len(t)] = torch.tensor(t)
        mask[i, :len(t)] = 1
        depth[i, :len(t)] = torch.tensor(ds[:max_len])
    return ids, mask, depth


def predict(model, d, vocab, max_len, batch=512):
    """P(C) for every program in d, in batches (all at once runs out of memory)."""
    out = []
    model.eval()
    dev = next(model.parameters()).device
    with torch.no_grad():
        progs = d["program"].tolist()
        for i in range(0, len(progs), batch):
            ids, m, dep = (t.to(dev) for t in encode(progs[i:i + batch], vocab, max_len))
            out.append(torch.sigmoid(model(ids, m, dep)).cpu())
    return torch.cat(out).numpy()


def metrics(d, p):
    """p = predicted P(C). Regret = best payoff minus the payoff p expects to get."""
    p = np.asarray(p, dtype=float)
    rC, rD = d["r_C"].values, d["r_D"].values
    got = p * rC + (1 - p) * rD
    out = {"agree_best": round(float(((p >= .5) == (d["best"] == "C")).mean()), 3),
           "regret": round(float((np.maximum(rC, rD) - got).mean()), 3)}
    if "llm_pC" in d and d["llm_pC"].notna().any():
        m = d["llm_pC"].notna().values
        out["agree_llm"] = round(float(((p[m] >= .5) == (d["llm_pC"].values[m] >= .5)).mean()), 3)
    return out


def load(a):
    g = pd.read_csv(a.labels)
    g = g[g["best"] != "tie"].drop_duplicates("program").reset_index(drop=True)
    if a.llm:
        llm = pd.read_csv(a.llm)
        llm = llm[(llm["p_C"] + llm["p_D"]) > 0]                    # drop unreadable answers
        llm = llm.assign(pC=llm["p_C"] / (llm["p_C"] + llm["p_D"]))
        llm = llm.groupby("program")["pC"].mean().rename("llm_pC")
        g = g.merge(llm, left_on="program", right_index=True, how="left")
        print(f"LLM answers found for {g['llm_pC'].notna().sum()} of {len(g)} programs")
    return g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("labels")
    ap.add_argument("--llm", default="", help="answers.csv from ask_model.py (optional)")
    ap.add_argument("--loss", choices=["best", "payoff", "imitate"], default="best",
                    help="best: weighted cross-entropy on the better move (default); "
                         "payoff: minus expected payoff (same optimum, flatter gradients); "
                         "imitate: copy the LLM's p_C")
    ap.add_argument("--train-max-size", type=int, default=13)
    ap.add_argument("--epochs", type=int, default=60)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--d", type=int, default=64)
    ap.add_argument("--layers", type=int, default=2)
    ap.add_argument("--heads", type=int, default=2)
    ap.add_argument("--depth", action="store_true",
                    help="give each token its nesting depth as an extra input")
    ap.add_argument("--bidirectional", action="store_true",
                    help="every token sees the whole program (encoder, read at <bos>)")
    ap.add_argument("--curriculum", type=int, default=0,
                    help="first train this many steps on the smallest bots (size <= 7) only")
    ap.add_argument("--out", default="player.pt")
    a = ap.parse_args()
    random.seed(a.seed); np.random.seed(a.seed); torch.manual_seed(a.seed)

    g = load(a)
    if a.loss == "imitate":
        if "llm_pC" not in g:
            raise SystemExit("--loss imitate needs --llm answers.csv")
        g = g[g["llm_pC"].notna()]
    small = g[g["size"] <= a.train_max_size].sample(frac=1, random_state=a.seed)
    long_ = g[g["size"] > a.train_max_size]
    n_test = int(len(small) * 0.2)
    tr, te = small.iloc[n_test:], small.iloc[:n_test]
    print(f"train {len(tr)} | test {len(te)} | long (size > {a.train_max_size}) {len(long_)}")
    print(f"share where C pays best: train {(tr['best'] == 'C').mean():.2f}")

    res = {}
    vec = CountVectorizer(tokenizer=tokenize, lowercase=False, token_pattern=None)
    lr = LogisticRegression(max_iter=2000).fit(vec.fit_transform(tr["program"]), tr["best"] == "C")
    for name, d in [("test", te), ("long", long_)]:
        if len(d):
            res[f"always_D/{name}"] = metrics(d, np.zeros(len(d)))
            res[f"logreg/{name}"] = metrics(d, lr.predict_proba(vec.transform(d["program"]))[:, 1])
            if "llm_pC" in d and d["llm_pC"].notna().all():
                res[f"LLM/{name}"] = metrics(d, d["llm_pC"].values)

    toks = sorted({t for p in g["program"] for t in tokenize(p)})
    vocab = {t: i for i, t in enumerate(["<pad>", "<bos>", "<eos>", "<unk>"] + toks)}
    max_len = max(len(tokenize(p)) for p in g["program"]) + 2
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    print(f"training on {dev}" + ("" if dev == "cuda" else "  (slow: no GPU found)"))
    model = Student(len(vocab), max_len, d=a.d, layers=a.layers, heads=a.heads,
                    depth=a.depth, bidirectional=a.bidirectional).to(dev)
    opt = torch.optim.AdamW(model.parameters(), lr=1e-3, weight_decay=0.01)
    Xi, Xm, Xd = (t.to(dev) for t in encode(tr["program"].tolist(), vocab, max_len))
    small_idx = torch.tensor(np.flatnonzero(tr["size"].values <= 7), device=dev)
    sizes = torch.tensor(tr["size"].values, device=dev)
    rC = torch.tensor(tr["r_C"].values, dtype=torch.float, device=dev)
    rD = torch.tensor(tr["r_D"].values, dtype=torch.float, device=dev)
    yl = (torch.tensor(tr["llm_pC"].values, dtype=torch.float, device=dev)
          if a.loss == "imitate" else None)

    def step(b):
        logit = model(Xi[b], Xm[b], Xd[b])
        if a.loss == "payoff":
            p = torch.sigmoid(logit)
            loss = -(p * rC[b] + (1 - p) * rD[b]).mean()
        elif a.loss == "best":
            # Same best answer as "payoff", easier to train: cross-entropy on the
            # better move, weighted by how much is at stake (|r_C - r_D|).
            gap = rC[b] - rD[b]
            loss = (gap.abs() * nn.functional.binary_cross_entropy_with_logits(
                logit, (gap > 0).float(), reduction="none")).mean()
        else:
            loss = nn.functional.binary_cross_entropy_with_logits(logit, yl[b])
        opt.zero_grad(); loss.backward(); opt.step()

    if a.curriculum and len(small_idx):
        # Stage 1: only the smallest bots (one guard, no nesting) until they are learned.
        model.train()
        for i in range(a.curriculum):
            step(small_idx[torch.randint(len(small_idx), (64,), device=dev)])
        sm = tr[tr["size"] <= 7]
        print(f"after {a.curriculum} curriculum steps on {len(sm)} small bots: "
              f"{metrics(sm, predict(model, sm, vocab, max_len))}", flush=True)

    for ep in range(a.epochs):
        model.train()
        for b in torch.randperm(len(rC), device=dev).split(64):
            step(b)
        if (ep + 1) % max(1, a.epochs // 5) == 0:
            print(f"epoch {ep + 1}: test {metrics(te, predict(model, te, vocab, max_len))}",
                  flush=True)

    model.eval()
    with torch.no_grad():
        for name, d in [("train", tr), ("test", te), ("long", long_)]:
            if len(d):
                res[f"student/{name}"] = metrics(d, predict(model, d, vocab, max_len))

    print(json.dumps(res, indent=1))
    torch.save({"state": {k: v.cpu() for k, v in model.state_dict().items()}, "vocab": vocab, "max_len": max_len,
                "d": a.d, "layers": a.layers, "depth": a.depth,
                "bidirectional": a.bidirectional}, a.out)
    print(f"saved {a.out}")


if __name__ == "__main__":
    main()
