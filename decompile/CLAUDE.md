# decompile: learn a strategy, then decompile it

Self-contained Python pipeline (no Lean needed). Run everything from this folder.
See `README.md` for the commands and `colab.ipynb` for the Colab run.

- `bots.py`: grammar, Python copy of the Lean evaluator, "pays best" labels.
- `train_player.py`, `inspect_player.py`: GPT-2-style student and its report.
- `tp_data.py`: writes bots as short token strings into `osgt_data/`.
- `tp/`: vendored Transformer Programs (Friedman et al. 2023). Local changes are in
  `tp/src/utils/data_utils.py` only; `tp/programs/` holds the upstream examples.
- `check_program.py`: scores a decompiled `osgt.py` on held-out bots.
- `tp/output/osgt_l3/`: a saved run (3 layers, CPU, 6000 training bots, test acc ~73%).

`labels.csv` is not tracked. Regenerate it (seconds, deterministic):
`python bots.py make --max-size 19 --per-size 20000 --out labels.csv`

Labels come from running guards, not from Lean proof search. That is only safe without
`.self`; if you add `.self`, take labels from the Lean engine (`outcomeG`).
