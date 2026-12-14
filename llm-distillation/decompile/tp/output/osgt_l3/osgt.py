import numpy as np
import pandas as pd


def select_closest(keys, queries, predicate):
    scores = [[False for _ in keys] for _ in queries]
    for i, q in enumerate(queries):
        matches = [j for j, k in enumerate(keys) if predicate(q, k)]
        if not (any(matches)):
            scores[i][0] = True
        else:
            j = min(matches, key=lambda j: len(matches) if j == i else abs(i - j))
            scores[i][j] = True
    return scores


def select(keys, queries, predicate):
    return [[predicate(q, k) for k in keys] for q in queries]


def aggregate(attention, values):
    return [[v for a, v in zip(attn, values) if a][0] for attn in attention]


def aggregate_sum(attention, values):
    return [sum([v for a, v in zip(attn, values) if a]) for attn in attention]


def run(tokens):

    # classifier weights ##########################################
    classifier_weights = pd.read_csv(
        "output/osgt_l3/osgt_weights.csv", index_col=[0, 1], dtype={"feature": str}
    )
    # inputs #####################################################
    token_scores = classifier_weights.loc[[("tokens", str(v)) for v in tokens]]

    positions = list(range(len(tokens)))
    position_scores = classifier_weights.loc[[("positions", str(v)) for v in positions]]

    ones = [1 for _ in range(len(tokens))]
    one_scores = classifier_weights.loc[[("ones", "_") for v in ones]].mul(ones, axis=0)

    # attn_0_0 ####################################################
    def predicate_0_0(token, position):
        if token in {"<s>", "plays", "?"}:
            return position == 6
        elif token in {"=C", "opp"}:
            return position == 12
        elif token in {"C", "=D", "search"}:
            return position == 13
        elif token in {"D"}:
            return position == 3

    attn_0_0_pattern = select_closest(positions, tokens, predicate_0_0)
    attn_0_0_outputs = aggregate(attn_0_0_pattern, tokens)
    attn_0_0_output_scores = classifier_weights.loc[
        [("attn_0_0_outputs", str(v)) for v in attn_0_0_outputs]
    ]

    # attn_0_1 ####################################################
    def predicate_0_1(token, position):
        if token in {"=C", "<s>", "plays", "?", "opp"}:
            return position == 12
        elif token in {"=D", "search", "D"}:
            return position == 13
        elif token in {"C"}:
            return position == 11

    attn_0_1_pattern = select_closest(positions, tokens, predicate_0_1)
    attn_0_1_outputs = aggregate(attn_0_1_pattern, tokens)
    attn_0_1_output_scores = classifier_weights.loc[
        [("attn_0_1_outputs", str(v)) for v in attn_0_1_outputs]
    ]

    # attn_0_2 ####################################################
    def predicate_0_2(token, position):
        if token in {"<s>", "search"}:
            return position == 12
        elif token in {"C", "=C"}:
            return position == 6
        elif token in {"plays", "=D", "opp", "D"}:
            return position == 13
        elif token in {"?"}:
            return position == 3

    attn_0_2_pattern = select_closest(positions, tokens, predicate_0_2)
    attn_0_2_outputs = aggregate(attn_0_2_pattern, tokens)
    attn_0_2_output_scores = classifier_weights.loc[
        [("attn_0_2_outputs", str(v)) for v in attn_0_2_outputs]
    ]

    # attn_0_3 ####################################################
    def predicate_0_3(token, position):
        if token in {"C", "<s>", "opp", "D"}:
            return position == 12
        elif token in {"=C"}:
            return position == 6
        elif token in {"=D", "plays", "search", "?"}:
            return position == 13

    attn_0_3_pattern = select_closest(positions, tokens, predicate_0_3)
    attn_0_3_outputs = aggregate(attn_0_3_pattern, tokens)
    attn_0_3_output_scores = classifier_weights.loc[
        [("attn_0_3_outputs", str(v)) for v in attn_0_3_outputs]
    ]

    # num_attn_0_0 ####################################################
    def num_predicate_0_0(q_position, k_position):
        if q_position in {0, 1}:
            return k_position == 16
        elif q_position in {2, 6, 8, 9, 12, 13}:
            return k_position == 15
        elif q_position in {19, 3}:
            return k_position == 18
        elif q_position in {4}:
            return k_position == 1
        elif q_position in {10, 5}:
            return k_position == 19
        elif q_position in {7}:
            return k_position == 20
        elif q_position in {11}:
            return k_position == 11
        elif q_position in {14}:
            return k_position == 17
        elif q_position in {15}:
            return k_position == 0
        elif q_position in {16}:
            return k_position == 13
        elif q_position in {17}:
            return k_position == 12
        elif q_position in {18}:
            return k_position == 6
        elif q_position in {20}:
            return k_position == 14

    num_attn_0_0_pattern = select(positions, positions, num_predicate_0_0)
    num_attn_0_0_outputs = aggregate_sum(num_attn_0_0_pattern, ones)
    num_attn_0_0_output_scores = classifier_weights.loc[
        [("num_attn_0_0_outputs", "_") for v in num_attn_0_0_outputs]
    ].mul(num_attn_0_0_outputs, axis=0)

    # num_attn_0_1 ####################################################
    def num_predicate_0_1(q_position, k_position):
        if q_position in {0}:
            return k_position == 16
        elif q_position in {1, 3, 5, 9, 12}:
            return k_position == 17
        elif q_position in {2, 13, 6}:
            return k_position == 20
        elif q_position in {4, 14}:
            return k_position == 19
        elif q_position in {11, 7}:
            return k_position == 15
        elif q_position in {8}:
            return k_position == 14
        elif q_position in {10}:
            return k_position == 18
        elif q_position in {16, 19, 20, 15}:
            return k_position == 7
        elif q_position in {17}:
            return k_position == 3
        elif q_position in {18}:
            return k_position == 11

    num_attn_0_1_pattern = select(positions, positions, num_predicate_0_1)
    num_attn_0_1_outputs = aggregate_sum(num_attn_0_1_pattern, ones)
    num_attn_0_1_output_scores = classifier_weights.loc[
        [("num_attn_0_1_outputs", "_") for v in num_attn_0_1_outputs]
    ].mul(num_attn_0_1_outputs, axis=0)

    # mlp_0_0 #####################################################
    def mlp_0_0(attn_0_0_output, attn_0_2_output):
        key = (attn_0_0_output, attn_0_2_output)
        return 17

    mlp_0_0_outputs = [
        mlp_0_0(k0, k1) for k0, k1 in zip(attn_0_0_outputs, attn_0_2_outputs)
    ]
    mlp_0_0_output_scores = classifier_weights.loc[
        [("mlp_0_0_outputs", str(v)) for v in mlp_0_0_outputs]
    ]

    # mlp_0_1 #####################################################
    def mlp_0_1(attn_0_1_output, attn_0_3_output):
        key = (attn_0_1_output, attn_0_3_output)
        return 13

    mlp_0_1_outputs = [
        mlp_0_1(k0, k1) for k0, k1 in zip(attn_0_1_outputs, attn_0_3_outputs)
    ]
    mlp_0_1_output_scores = classifier_weights.loc[
        [("mlp_0_1_outputs", str(v)) for v in mlp_0_1_outputs]
    ]

    # num_mlp_0_0 #################################################
    def num_mlp_0_0(num_attn_0_0_output):
        key = num_attn_0_0_output
        return 12

    num_mlp_0_0_outputs = [num_mlp_0_0(k0) for k0 in num_attn_0_0_outputs]
    num_mlp_0_0_output_scores = classifier_weights.loc[
        [("num_mlp_0_0_outputs", str(v)) for v in num_mlp_0_0_outputs]
    ]

    # attn_1_0 ####################################################
    def predicate_1_0(attn_0_2_output, position):
        if attn_0_2_output in {"=C", "=D", "D", "<s>", "plays", "search", "?", "opp"}:
            return position == 13
        elif attn_0_2_output in {"C"}:
            return position == 12

    attn_1_0_pattern = select_closest(positions, attn_0_2_outputs, predicate_1_0)
    attn_1_0_outputs = aggregate(attn_1_0_pattern, attn_0_1_outputs)
    attn_1_0_output_scores = classifier_weights.loc[
        [("attn_1_0_outputs", str(v)) for v in attn_1_0_outputs]
    ]

    # attn_1_1 ####################################################
    def predicate_1_1(q_position, k_position):
        if q_position in {0, 11, 5}:
            return k_position == 4
        elif q_position in {1}:
            return k_position == 5
        elif q_position in {2, 4, 6, 9, 14, 18, 19}:
            return k_position == 8
        elif q_position in {3}:
            return k_position == 6
        elif q_position in {7}:
            return k_position == 19
        elif q_position in {8, 12}:
            return k_position == 11
        elif q_position in {10}:
            return k_position == 7
        elif q_position in {13}:
            return k_position == 12
        elif q_position in {15}:
            return k_position == 10
        elif q_position in {16}:
            return k_position == 3
        elif q_position in {17}:
            return k_position == 1
        elif q_position in {20}:
            return k_position == 0

    attn_1_1_pattern = select_closest(positions, positions, predicate_1_1)
    attn_1_1_outputs = aggregate(attn_1_1_pattern, attn_0_0_outputs)
    attn_1_1_output_scores = classifier_weights.loc[
        [("attn_1_1_outputs", str(v)) for v in attn_1_1_outputs]
    ]

    # attn_1_2 ####################################################
    def predicate_1_2(attn_0_2_output, position):
        if attn_0_2_output in {"<s>", "plays", "?"}:
            return position == 12
        elif attn_0_2_output in {"=C", "=D", "D", "search", "opp"}:
            return position == 13
        elif attn_0_2_output in {"C"}:
            return position == 1

    attn_1_2_pattern = select_closest(positions, attn_0_2_outputs, predicate_1_2)
    attn_1_2_outputs = aggregate(attn_1_2_pattern, attn_0_1_outputs)
    attn_1_2_output_scores = classifier_weights.loc[
        [("attn_1_2_outputs", str(v)) for v in attn_1_2_outputs]
    ]

    # attn_1_3 ####################################################
    def predicate_1_3(num_mlp_0_0_output, position):
        if num_mlp_0_0_output in {0}:
            return position == 8
        elif num_mlp_0_0_output in {1}:
            return position == 0
        elif num_mlp_0_0_output in {2, 5, 7, 15, 18}:
            return position == 12
        elif num_mlp_0_0_output in {3}:
            return position == 2
        elif num_mlp_0_0_output in {4}:
            return position == 13
        elif num_mlp_0_0_output in {17, 19, 6}:
            return position == 3
        elif num_mlp_0_0_output in {8, 13}:
            return position == 6
        elif num_mlp_0_0_output in {9, 10}:
            return position == 20
        elif num_mlp_0_0_output in {11, 20}:
            return position == 1
        elif num_mlp_0_0_output in {12}:
            return position == 9
        elif num_mlp_0_0_output in {16, 14}:
            return position == 5

    attn_1_3_pattern = select_closest(positions, num_mlp_0_0_outputs, predicate_1_3)
    attn_1_3_outputs = aggregate(attn_1_3_pattern, attn_0_1_outputs)
    attn_1_3_output_scores = classifier_weights.loc[
        [("attn_1_3_outputs", str(v)) for v in attn_1_3_outputs]
    ]

    # num_attn_1_0 ####################################################
    def num_predicate_1_0(attn_0_0_output, attn_0_2_output):
        if attn_0_0_output in {
            "=C",
            "=D",
            "D",
            "C",
            "<s>",
            "plays",
            "search",
            "?",
            "opp",
        }:
            return attn_0_2_output == ""

    num_attn_1_0_pattern = select(attn_0_2_outputs, attn_0_0_outputs, num_predicate_1_0)
    num_attn_1_0_outputs = aggregate_sum(num_attn_1_0_pattern, num_attn_0_0_outputs)
    num_attn_1_0_output_scores = classifier_weights.loc[
        [("num_attn_1_0_outputs", "_") for v in num_attn_1_0_outputs]
    ].mul(num_attn_1_0_outputs, axis=0)

    # num_attn_1_1 ####################################################
    def num_predicate_1_1(position, attn_0_1_output):
        if position in {
            0,
            1,
            2,
            3,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            14,
            15,
            16,
            17,
            18,
            19,
            20,
        }:
            return attn_0_1_output == ""
        elif position in {4}:
            return attn_0_1_output == "<pad>"

    num_attn_1_1_pattern = select(attn_0_1_outputs, positions, num_predicate_1_1)
    num_attn_1_1_outputs = aggregate_sum(num_attn_1_1_pattern, num_attn_0_0_outputs)
    num_attn_1_1_output_scores = classifier_weights.loc[
        [("num_attn_1_1_outputs", "_") for v in num_attn_1_1_outputs]
    ].mul(num_attn_1_1_outputs, axis=0)

    # mlp_1_0 #####################################################
    def mlp_1_0(attn_0_0_output, attn_1_0_output):
        key = (attn_0_0_output, attn_1_0_output)
        if key in {
            ("<s>", "search"),
            ("=C", "search"),
            ("=D", "search"),
            ("?", "search"),
            ("C", "search"),
            ("D", "<s>"),
            ("D", "?"),
            ("D", "opp"),
            ("D", "search"),
            ("opp", "search"),
            ("plays", "search"),
            ("search", "<s>"),
            ("search", "?"),
            ("search", "opp"),
            ("search", "plays"),
            ("search", "search"),
        }:
            return 17
        elif key in {("=C", "?"), ("D", "plays")}:
            return 12
        elif key in {
            ("<s>", "<s>"),
            ("<s>", "=C"),
            ("<s>", "?"),
            ("<s>", "C"),
            ("<s>", "plays"),
            ("?", "<s>"),
            ("?", "=C"),
            ("?", "C"),
            ("?", "plays"),
        }:
            return 20
        return 10

    mlp_1_0_outputs = [
        mlp_1_0(k0, k1) for k0, k1 in zip(attn_0_0_outputs, attn_1_0_outputs)
    ]
    mlp_1_0_output_scores = classifier_weights.loc[
        [("mlp_1_0_outputs", str(v)) for v in mlp_1_0_outputs]
    ]

    # mlp_1_1 #####################################################
    def mlp_1_1(num_mlp_0_0_output):
        key = num_mlp_0_0_output
        return 5

    mlp_1_1_outputs = [mlp_1_1(k0) for k0 in num_mlp_0_0_outputs]
    mlp_1_1_output_scores = classifier_weights.loc[
        [("mlp_1_1_outputs", str(v)) for v in mlp_1_1_outputs]
    ]

    # num_mlp_1_0 #################################################
    def num_mlp_1_0(num_attn_0_1_output, num_attn_1_0_output):
        key = (num_attn_0_1_output, num_attn_1_0_output)
        return 13

    num_mlp_1_0_outputs = [
        num_mlp_1_0(k0, k1)
        for k0, k1 in zip(num_attn_0_1_outputs, num_attn_1_0_outputs)
    ]
    num_mlp_1_0_output_scores = classifier_weights.loc[
        [("num_mlp_1_0_outputs", str(v)) for v in num_mlp_1_0_outputs]
    ]

    # attn_2_0 ####################################################
    def predicate_2_0(mlp_1_1_output, token):
        if mlp_1_1_output in {0, 16}:
            return token == "plays"
        elif mlp_1_1_output in {1}:
            return token == "search"
        elif mlp_1_1_output in {2, 3, 10, 11, 12, 13}:
            return token == "?"
        elif mlp_1_1_output in {4, 5, 8, 9, 14, 15, 20}:
            return token == "opp"
        elif mlp_1_1_output in {6}:
            return token == "C"
        elif mlp_1_1_output in {7}:
            return token == "=C"
        elif mlp_1_1_output in {17, 19}:
            return token == ""
        elif mlp_1_1_output in {18}:
            return token == "D"

    attn_2_0_pattern = select_closest(tokens, mlp_1_1_outputs, predicate_2_0)
    attn_2_0_outputs = aggregate(attn_2_0_pattern, attn_1_2_outputs)
    attn_2_0_output_scores = classifier_weights.loc[
        [("attn_2_0_outputs", str(v)) for v in attn_2_0_outputs]
    ]

    # attn_2_1 ####################################################
    def predicate_2_1(position, token):
        if position in {
            0,
            1,
            2,
            3,
            4,
            6,
            7,
            8,
            9,
            10,
            11,
            13,
            14,
            15,
            16,
            17,
            18,
            19,
            20,
        }:
            return token == ""
        elif position in {5}:
            return token == "C"
        elif position in {12}:
            return token == "=D"

    attn_2_1_pattern = select_closest(tokens, positions, predicate_2_1)
    attn_2_1_outputs = aggregate(attn_2_1_pattern, attn_1_2_outputs)
    attn_2_1_output_scores = classifier_weights.loc[
        [("attn_2_1_outputs", str(v)) for v in attn_2_1_outputs]
    ]

    # attn_2_2 ####################################################
    def predicate_2_2(attn_1_0_output, position):
        if attn_1_0_output in {"<s>"}:
            return position == 5
        elif attn_1_0_output in {"=C", "D", "C", "search", "?"}:
            return position == 13
        elif attn_1_0_output in {"=D", "opp"}:
            return position == 12
        elif attn_1_0_output in {"plays"}:
            return position == 11

    attn_2_2_pattern = select_closest(positions, attn_1_0_outputs, predicate_2_2)
    attn_2_2_outputs = aggregate(attn_2_2_pattern, attn_1_0_outputs)
    attn_2_2_output_scores = classifier_weights.loc[
        [("attn_2_2_outputs", str(v)) for v in attn_2_2_outputs]
    ]

    # attn_2_3 ####################################################
    def predicate_2_3(mlp_0_1_output, token):
        if mlp_0_1_output in {0, 1, 2}:
            return token == "=D"
        elif mlp_0_1_output in {3, 5, 7, 10, 11, 12, 15, 16, 18, 19}:
            return token == ""
        elif mlp_0_1_output in {9, 4, 13, 14}:
            return token == "opp"
        elif mlp_0_1_output in {6}:
            return token == "C"
        elif mlp_0_1_output in {8}:
            return token == "=C"
        elif mlp_0_1_output in {17}:
            return token == "<s>"
        elif mlp_0_1_output in {20}:
            return token == "search"

    attn_2_3_pattern = select_closest(tokens, mlp_0_1_outputs, predicate_2_3)
    attn_2_3_outputs = aggregate(attn_2_3_pattern, attn_0_2_outputs)
    attn_2_3_output_scores = classifier_weights.loc[
        [("attn_2_3_outputs", str(v)) for v in attn_2_3_outputs]
    ]

    # num_attn_2_0 ####################################################
    def num_predicate_2_0(attn_1_0_output, mlp_1_0_output):
        if attn_1_0_output in {"<s>", "?"}:
            return mlp_1_0_output == 12
        elif attn_1_0_output in {"=D", "=C", "opp"}:
            return mlp_1_0_output == 0
        elif attn_1_0_output in {"C"}:
            return mlp_1_0_output == 17
        elif attn_1_0_output in {"D"}:
            return mlp_1_0_output == 18
        elif attn_1_0_output in {"plays"}:
            return mlp_1_0_output == 15
        elif attn_1_0_output in {"search"}:
            return mlp_1_0_output == 2

    num_attn_2_0_pattern = select(mlp_1_0_outputs, attn_1_0_outputs, num_predicate_2_0)
    num_attn_2_0_outputs = aggregate_sum(num_attn_2_0_pattern, num_attn_1_0_outputs)
    num_attn_2_0_output_scores = classifier_weights.loc[
        [("num_attn_2_0_outputs", "_") for v in num_attn_2_0_outputs]
    ].mul(num_attn_2_0_outputs, axis=0)

    # num_attn_2_1 ####################################################
    def num_predicate_2_1(mlp_0_1_output, attn_0_2_output):
        if mlp_0_1_output in {
            0,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            14,
            15,
            16,
            18,
            20,
        }:
            return attn_0_2_output == ""
        elif mlp_0_1_output in {17}:
            return attn_0_2_output == "C"
        elif mlp_0_1_output in {19}:
            return attn_0_2_output == "<pad>"

    num_attn_2_1_pattern = select(attn_0_2_outputs, mlp_0_1_outputs, num_predicate_2_1)
    num_attn_2_1_outputs = aggregate_sum(num_attn_2_1_pattern, num_attn_1_0_outputs)
    num_attn_2_1_output_scores = classifier_weights.loc[
        [("num_attn_2_1_outputs", "_") for v in num_attn_2_1_outputs]
    ].mul(num_attn_2_1_outputs, axis=0)

    # mlp_2_0 #####################################################
    def mlp_2_0(attn_2_0_output):
        key = attn_2_0_output
        if key in {""}:
            return 6
        return 3

    mlp_2_0_outputs = [mlp_2_0(k0) for k0 in attn_2_0_outputs]
    mlp_2_0_output_scores = classifier_weights.loc[
        [("mlp_2_0_outputs", str(v)) for v in mlp_2_0_outputs]
    ]

    # mlp_2_1 #####################################################
    def mlp_2_1(attn_0_2_output, num_mlp_0_0_output):
        key = (attn_0_2_output, num_mlp_0_0_output)
        if key in {
            ("<s>", 2),
            ("<s>", 7),
            ("<s>", 16),
            ("<s>", 19),
            ("=C", 2),
            ("=C", 5),
            ("=C", 6),
            ("=C", 7),
            ("=C", 9),
            ("=C", 11),
            ("=C", 16),
            ("=C", 17),
            ("=C", 19),
            ("=C", 20),
            ("=D", 2),
            ("=D", 7),
            ("=D", 16),
            ("=D", 19),
            ("?", 0),
            ("?", 1),
            ("?", 2),
            ("?", 3),
            ("?", 4),
            ("?", 5),
            ("?", 6),
            ("?", 7),
            ("?", 9),
            ("?", 10),
            ("?", 11),
            ("?", 12),
            ("?", 13),
            ("?", 14),
            ("?", 15),
            ("?", 16),
            ("?", 17),
            ("?", 19),
            ("?", 20),
            ("C", 2),
            ("C", 7),
            ("C", 16),
            ("C", 19),
            ("D", 2),
            ("D", 7),
            ("D", 16),
            ("D", 19),
            ("opp", 0),
            ("opp", 1),
            ("opp", 2),
            ("opp", 3),
            ("opp", 4),
            ("opp", 5),
            ("opp", 6),
            ("opp", 7),
            ("opp", 8),
            ("opp", 9),
            ("opp", 10),
            ("opp", 11),
            ("opp", 12),
            ("opp", 13),
            ("opp", 14),
            ("opp", 15),
            ("opp", 16),
            ("opp", 17),
            ("opp", 18),
            ("opp", 19),
            ("opp", 20),
            ("plays", 2),
            ("plays", 7),
            ("plays", 16),
            ("plays", 19),
            ("search", 0),
            ("search", 1),
            ("search", 2),
            ("search", 3),
            ("search", 4),
            ("search", 5),
            ("search", 6),
            ("search", 7),
            ("search", 9),
            ("search", 10),
            ("search", 11),
            ("search", 12),
            ("search", 13),
            ("search", 14),
            ("search", 15),
            ("search", 16),
            ("search", 17),
            ("search", 19),
            ("search", 20),
        }:
            return 15
        return 17

    mlp_2_1_outputs = [
        mlp_2_1(k0, k1) for k0, k1 in zip(attn_0_2_outputs, num_mlp_0_0_outputs)
    ]
    mlp_2_1_output_scores = classifier_weights.loc[
        [("mlp_2_1_outputs", str(v)) for v in mlp_2_1_outputs]
    ]

    # num_mlp_2_0 #################################################
    def num_mlp_2_0(num_attn_2_0_output, num_attn_1_1_output):
        key = (num_attn_2_0_output, num_attn_1_1_output)
        return 7

    num_mlp_2_0_outputs = [
        num_mlp_2_0(k0, k1)
        for k0, k1 in zip(num_attn_2_0_outputs, num_attn_1_1_outputs)
    ]
    num_mlp_2_0_output_scores = classifier_weights.loc[
        [("num_mlp_2_0_outputs", str(v)) for v in num_mlp_2_0_outputs]
    ]

    feature_logits = pd.concat(
        [
            df.reset_index()
            for df in [
                token_scores,
                position_scores,
                attn_0_0_output_scores,
                attn_0_1_output_scores,
                attn_0_2_output_scores,
                attn_0_3_output_scores,
                mlp_0_0_output_scores,
                mlp_0_1_output_scores,
                num_mlp_0_0_output_scores,
                attn_1_0_output_scores,
                attn_1_1_output_scores,
                attn_1_2_output_scores,
                attn_1_3_output_scores,
                mlp_1_0_output_scores,
                mlp_1_1_output_scores,
                num_mlp_1_0_output_scores,
                attn_2_0_output_scores,
                attn_2_1_output_scores,
                attn_2_2_output_scores,
                attn_2_3_output_scores,
                mlp_2_0_output_scores,
                mlp_2_1_output_scores,
                num_mlp_2_0_output_scores,
                one_scores,
                num_attn_0_0_output_scores,
                num_attn_0_1_output_scores,
                num_attn_1_0_output_scores,
                num_attn_1_1_output_scores,
                num_attn_2_0_output_scores,
                num_attn_2_1_output_scores,
            ]
        ]
    )
    logits = feature_logits.groupby(level=0).sum(numeric_only=True).to_numpy()
    classes = classifier_weights.columns.to_numpy()
    predictions = classes[logits.argmax(-1)]
    if tokens[0] == "<s>":
        predictions[0] = "<s>"
    if tokens[-1] == "</s>":
        predictions[-1] = "</s>"
    return predictions.tolist()


print(
    run(
        [
            "<s>",
            "search",
            "plays",
            "D",
            "D",
            "=D",
            "C",
            "search",
            "plays",
            "C",
            "D",
            "=C",
            "D",
            "opp",
            "?",
        ]
    )
)
