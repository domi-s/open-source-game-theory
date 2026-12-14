# Training a small transformer to play open-source PD bots, then decompiling it

Three steps: **make bots → train a player → turn the player into readable code.**

```
bots.py           grammar, Python copy of the Lean evaluator, "pays best" labels
train_player.py   GPT-2-style student trained to play well (or to copy an LLM)
tp_data.py        writes the bots as short token strings for Transformer Programs
tp/               Transformer Programs (Friedman et al. 2023), with an `osgt` dataset added
check_program.py  runs the decompiled Python program on held-out (and longer) bots
```

## Run on Colab

Open `llm-distillation/decompile/colab.ipynb` (in Colab: File > Open notebook > GitHub, repo `domi-s/open-source-game-theory`,
branch `ds/decompile`), pick a GPU runtime and run the cells. The last section installs Claude Code.

`labels.csv` is not in git; step 1 below rebuilds it.

## 1. Make labelled bots

```bash
python bots.py make --max-size 19 --per-size 20000 --out labels.csv
# or label your own list:
python bots.py label programs.tsv --out labels.csv
```

For each bot B, `bots.py` pretends you are `.const C`, runs B against you, and does the
same for `.const D`. Your payoff for each gives `r_C`, `r_D` and `best`.
(Payoffs: CC=3, CD=0, DC=5, DD=1. These are in `PAYOFF` in bots.py.)

What this works out to: **C pays best exactly when B copies you**, meaning it plays C
against `.const C` and D against `.const D`. Against anything else, D pays best. So the
model has to learn "does this program copy its opponent?", which means it has to
evaluate nested `.search` guards.

**Assumption to check:** `.search k φ p q` is decided by *running* φ, not by Lean's
bounded proof search. For this grammar (no `.self`) the two agree when `k` is big enough.
If you add `.self`, take labels from the Lean engine (`outcomeG`) instead.
A good sanity check: compare a few hundred labels against the engine.

Program counts by size: 3 (size 1), 162 (size 7), 34,992 (size 13), about 10 million (size 19).

## 2. Train a player (GPT-2-style student)

```bash
python train_player.py labels.csv                       # learn to play well
python train_player.py labels.csv --llm answers.csv     # ...and compare with the LLM
python train_player.py labels.csv --llm answers.csv --loss imitate   # copy the LLM instead
```

The loss is your expected payoff. The game is one-shot with two moves, so both payoffs
are known ahead of time and no reinforcement learning is needed. `--loss best`
(the default) is weighted cross-entropy on the better move. It has the same optimum as
`--loss payoff` but trains better: plain payoff loss got stuck at "always D".

**Recommended settings** (from short comparison runs; the plain GPT-2 student stalls at ~72%):

```bash
python train_player.py labels.csv --bidirectional --depth --curriculum 3000 --d 128 --layers 4 --epochs 100
```

- `--bidirectional`: every token sees the whole program (GPT-2 only looks backwards). The biggest single gain.
- `--depth`: each token also gets its nesting depth (open brackets around it), so the tree is given.
- `--curriculum N`: first N steps on the smallest bots only (one guard, no nesting).

Short CPU runs (2 layers, d=64, 25 epochs, 6.5k training bots; one seed, so ±1–2 points):

| options | train | test | long |
|---|---|---|---|
| none (GPT-2) | 74.1 | 72.1 | 61.8 |
| --curriculum 3000 | 74.8 | 73.1 | 63.1 |
| --depth | 73.5 | 73.4 | 65.6 |
| --bidirectional | 77.5 | 75.0 | 58.1 |
| --bidirectional --depth | 78.9 | 76.4 | 70.2 |
| all three | 80.9 | 78.4 | 69.9 |

Training uses sizes ≤ 13. Size 19 is the "long" set, which tests whether the rule
carries over to bigger programs.

## 3. Transformer Programs: train, then decompile

This model already looks both ways (it isn't left-to-right), so `--bidirectional` has no
counterpart here. Depth tags (`tp_data.py --depth`) do carry over. Curriculum doesn't, so
run size ≤ 7 on its own first instead. Note: with `--depth`, bigger bots contain depths
never seen in training (`@4`), and the decompiled program has no rule for those, so
`long` scores will be low by construction. Judge `--depth` runs on `test`.

```bash
python tp_data.py labels.csv --out osgt_data            # add --max-train 6000 on CPU
# add --depth to tag tokens with their nesting depth (search@0 plays@1 ...);
# add --train-max-size 7 for a first, easy-to-read run on one-guard bots
cd tp
export OSGT_DIR=../osgt_data PYTHONPATH=.
python src/run.py --dataset osgt --n_epochs 100 --batch_size 128 --lr 5e-2 \
  --n_layers 3 --n_heads_cat 4 --n_heads_num 2 --n_cat_mlps 2 --n_num_mlps 1 \
  --one_hot_embed --count_only --device cuda --save --save_code --output_dir output/osgt
cd ..
python check_program.py tp/output/osgt --data osgt_data
```

`tp/output/osgt/osgt.py` is the trained model written out as plain Python
(attention = `select` with readable predicates, MLPs = lookup tables). Read it to find
the rule, check it with `check_program.py`, and simplify it by hand into a bot.
That bot can then go into Lean.

Changes made to the original Transformer Programs code (all in `tp/src/utils/data_utils.py`):
- added the `osgt` dataset (reads `$OSGT_DIR/{train,val,test}.tsv`)
- the answer is read at a final `?` token (the decompiler overwrites `<s>`/`</s>`)
- sequences are padded to fit `long.tsv` too, so the program can run on longer bots
- `tokenize` now respects its `max_len` argument
- the NLP-only imports (datasets, gensim, nltk) are optional

Install: `pip install torch transformers scikit-learn pandas einops tqdm black seqeval`.
On a CPU, one epoch over 6,000 bots takes roughly 30 seconds. Use a GPU (Colab) for real runs.
