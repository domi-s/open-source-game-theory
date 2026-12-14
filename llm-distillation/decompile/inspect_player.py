"""
See how a trained player (player.pt from train_player.py) plays against bots.

    python inspect_player.py                       # named example bots + summary on labels.csv
    python inspect_player.py --bot ".search k (.plays .opp .opp Action.C) (.const Action.C) (.const Action.D)"
    python inspect_player.py --sample 20           # also show 20 random bots it gets wrong

For each bot it shows:
    player   the move the player picks (and how sure it is, P(C))
    bot      what the bot plays back (the bot is run against a constant bot making the player's move)
    payoff   the player's payoff, and the best it could have got

The summary splits results by bot TYPE, which is the most useful thing to show:
    copier    plays C vs C and D vs D  -> C pays best
    always C / always D / opposite     -> D pays best
A player that only learned "mostly defect" does well on the last three and fails on copiers.

Writes player_report.csv (one row per bot) for your own tables and plots.
"""
import argparse
import numpy as np, pandas as pd, torch

from bots import parse, label, show, play, size, CONST, PAYOFF
from train_player import build_model, predict

EXAMPLES = {
    "CooperateBot": ".const Action.C",
    "DefectBot": ".const Action.D",
    "MirrorBot (plays what opp plays)": ".opp",
    "Copier: C if opp cooperates with itself": ".search k (.plays .opp .opp Action.C) (.const Action.C) (.const Action.D)",
    "Copier: D if opp defects vs DefectBot": ".search k (.plays .opp (.const Action.D) Action.D) (.const Action.D) (.const Action.C)",
    "Opposite: D if opp cooperates with itself": ".search k (.plays .opp .opp Action.C) (.const Action.D) (.const Action.C)",
    "Always C in disguise (guard about two constants)": ".search k (.plays (.const Action.C) .opp Action.C) (.const Action.C) (.const Action.D)",
    "Nested copier": ".search k (.plays (.search k (.plays .opp .opp Action.C) (.const Action.C) (.const Action.D)) .opp Action.C) (.const Action.C) (.const Action.D)",
}

TYPE = {("C", "D"): "copier", ("C", "C"): "always C", ("D", "D"): "always D", ("D", "C"): "opposite"}


def load_player(path):
    ck = torch.load(path, map_location="cpu")
    return build_model(ck), ck["vocab"], ck["max_len"]


def rows_for(programs, model, vocab, max_len):
    progs = [show(parse(p)) for p in programs]          # normalise the spelling
    pC = predict(model, pd.DataFrame({"program": progs}), vocab, max_len)
    rows = []
    for prog, p in zip(progs, pC):
        lab = label(parse(prog))
        move = "C" if p >= .5 else "D"
        back = play(200, parse(prog), CONST[move])
        rows.append({"program": prog, "size": size(parse(prog)), "type": TYPE[(lab["vs_C"], lab["vs_D"])],
                     "P(C)": round(float(p), 3), "player": move, "bot": back,
                     "payoff": PAYOFF[(move, back)], "best_payoff": max(lab["r_C"], lab["r_D"]),
                     "best": lab["best"], "right": move == lab["best"]})
    return pd.DataFrame(rows)


def print_table(df, names=None):
    for i, r in df.reset_index(drop=True).iterrows():
        name = names[i] if names else r["program"]
        mark = "ok   " if r["right"] else "WRONG"
        print(f"{mark} player {r['player']} (P(C)={r['P(C)']:.2f})  bot {r['bot']}  "
              f"payoff {r['payoff']}/{r['best_payoff']}  [{r['type']}]  {name}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--player", default="player.pt")
    ap.add_argument("--labels", default="labels.csv")
    ap.add_argument("--bot", action="append", default=[], help="a bot to test (repeatable)")
    ap.add_argument("--sample", type=int, default=0, help="show this many random mistakes")
    ap.add_argument("--max-rows", type=int, default=8000, help="bots per size for the summary")
    a = ap.parse_args()
    model, vocab, max_len = load_player(a.player)

    print("== example bots ==")
    if a.bot:
        print_table(rows_for(a.bot, model, vocab, max_len))
    else:
        print_table(rows_for(list(EXAMPLES.values()), model, vocab, max_len), list(EXAMPLES))

    lab = pd.read_csv(a.labels)
    lab = lab.sample(frac=1, random_state=0).groupby("size").head(a.max_rows)
    df = rows_for(lab["program"].tolist(), model, vocab, max_len)
    df.to_csv("player_report.csv", index=False)

    regret = df["best_payoff"] - df["payoff"]
    print(f"\n== summary on {len(df)} bots from {a.labels} (training used sizes <= 13) ==")
    print(f"picks the best move: {df['right'].mean():.1%}   "
          f"average payoff: {df['payoff'].mean():.2f} (best possible {df['best_payoff'].mean():.2f})   "
          f"cooperates: {(df['player'] == 'C').mean():.1%}")
    print(f"always defecting would pick the best move {(df['best'] == 'D').mean():.1%} of the time\n")

    t = (df.assign(regret=regret).groupby(["type"])
           .agg(bots=("right", "size"), best_move=("right", "mean"),
                cooperates=("player", lambda s: (s == "C").mean()), avg_loss=("regret", "mean")))
    print("By bot type (best_move = share where it picked the move that pays best):")
    print(t.to_markdown(floatfmt=".2f"))
    s = (df.assign(regret=regret).groupby("size")
           .agg(bots=("right", "size"), best_move=("right", "mean"), avg_loss=("regret", "mean")))
    print("\nBy program size (19 = bigger than anything in training):")
    print(s.to_markdown(floatfmt=".2f"))

    if a.sample:
        wrong = df[~df["right"]]
        print(f"\n== {min(a.sample, len(wrong))} random mistakes ==")
        print_table(wrong.sample(min(a.sample, len(wrong)), random_state=0))
    print("\nsaved player_report.csv")


if __name__ == "__main__":
    main()
