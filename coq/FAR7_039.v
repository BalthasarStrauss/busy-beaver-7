(* FAR7_039.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 39/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (35%uint63, 2%uint63); (37%uint63, 3%uint63); (47%uint63, 4%uint63); (49%uint63, 5%uint63); (51%uint63, 6%uint63); (53%uint63, 7%uint63); (55%uint63, 8%uint63); (57%uint63, 9%uint63); (59%uint63, 10%uint63); (59%uint63, 10%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 33%uint63); (12%uint63, 36%uint63); (12%uint63, 38%uint63); (12%uint63, 40%uint63); (12%uint63, 42%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (12%uint63, 30%uint63); (15%uint63, 24%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63); (35%uint63, 2%uint63); (12%uint63, 30%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 4%uint63); (22%uint63, 13%uint63); (2%uint63, 3%uint63); (5%uint63, 3%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (6%uint63, 3%uint63); (7%uint63, 3%uint63); (8%uint63, 3%uint63); (9%uint63, 3%uint63); (10%uint63, 3%uint63); (11%uint63, 3%uint63); (12%uint63, 3%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (21%uint63, 31%uint63); (21%uint63, 32%uint63); (21%uint63, 33%uint63); (21%uint63, 34%uint63); (21%uint63, 35%uint63); (21%uint63, 36%uint63); (21%uint63, 37%uint63); (21%uint63, 37%uint63); (38%uint63, 3%uint63); (39%uint63, 3%uint63); (51%uint63, 3%uint63); (52%uint63, 3%uint63); (53%uint63, 3%uint63); (54%uint63, 3%uint63); (55%uint63, 3%uint63); (55%uint63, 3%uint63); (23%uint63, 40%uint63); (23%uint63, 41%uint63); (45%uint63, 3%uint63); (46%uint63, 3%uint63); (27%uint63, 49%uint63); (27%uint63, 50%uint63); (29%uint63, 20%uint63); (25%uint63, 47%uint63); (25%uint63, 48%uint63); (42%uint63, 3%uint63); (43%uint63, 3%uint63); (44%uint63, 3%uint63); (44%uint63, 3%uint63); (23%uint63, 56%uint63); (23%uint63, 57%uint63); (23%uint63, 58%uint63); (23%uint63, 59%uint63); (23%uint63, 59%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (21%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 24%uint63); (22%uint63, 6%uint63); (5%uint63, 32%uint63); (43%uint63, 7%uint63); (8%uint63, 51%uint63); (9%uint63, 52%uint63); (43%uint63, 10%uint63); (43%uint63, 11%uint63); (12%uint63, 54%uint63); (13%uint63, 56%uint63); (43%uint63, 14%uint63); (43%uint63, 15%uint63); (16%uint63, 56%uint63); (17%uint63, 56%uint63); (43%uint63, 18%uint63); (43%uint63, 19%uint63); (20%uint63, 56%uint63); (20%uint63, 56%uint63); (43%uint63, 19%uint63); (36%uint63, 23%uint63); (37%uint63, 27%uint63); (26%uint63, 32%uint63); (25%uint63, 24%uint63); (28%uint63, 6%uint63); (43%uint63, 34%uint63); (39%uint63, 32%uint63); (37%uint63, 29%uint63); (40%uint63, 32%uint63); (42%uint63, 32%uint63); (37%uint63, 30%uint63); (33%uint63, 24%uint63); (31%uint63, 6%uint63); (35%uint63, 52%uint63); (43%uint63, 41%uint63); (36%uint63, 46%uint63); (36%uint63, 48%uint63); (36%uint63, 50%uint63); (43%uint63, 62%uint63); (43%uint63, 62%uint63); (57%uint63, 56%uint63); (43%uint63, 62%uint63); (38%uint63, 27%uint63); (42%uint63, 32%uint63); (42%uint63, 32%uint63); (26%uint63, 32%uint63); (42%uint63, 32%uint63); (26%uint63, 32%uint63); (42%uint63, 32%uint63); (26%uint63, 32%uint63); (61%uint63, 24%uint63); (61%uint63, 24%uint63); (37%uint63, 44%uint63); (61%uint63, 24%uint63); (37%uint63, 45%uint63); (61%uint63, 24%uint63); (43%uint63, 15%uint63); (37%uint63, 30%uint63); (37%uint63, 47%uint63); (37%uint63, 49%uint63); (53%uint63, 6%uint63); (35%uint63, 52%uint63); (43%uint63, 19%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 5%uint63); (11%uint63, 7%uint63); (12%uint63, 8%uint63); (41%uint63, 2%uint63); (16%uint63, 29%uint63); (50%uint63, 3%uint63); (24%uint63, 37%uint63); (25%uint63, 38%uint63); (22%uint63, 14%uint63); (23%uint63, 17%uint63); (50%uint63, 9%uint63); (50%uint63, 10%uint63); (35%uint63, 19%uint63); (25%uint63, 38%uint63); (42%uint63, 39%uint63); (50%uint63, 13%uint63); (25%uint63, 38%uint63); (45%uint63, 26%uint63); (44%uint63, 61%uint63); (48%uint63, 27%uint63); (47%uint63, 40%uint63); (50%uint63, 15%uint63); (50%uint63, 21%uint63); (50%uint63, 18%uint63); (50%uint63, 20%uint63); (44%uint63, 61%uint63); (44%uint63, 61%uint63); (56%uint63, 36%uint63); (16%uint63, 29%uint63); (63%uint63, 57%uint63); (63%uint63, 60%uint63); (47%uint63, 40%uint63); (47%uint63, 40%uint63); (48%uint63, 62%uint63); (50%uint63, 28%uint63); (25%uint63, 38%uint63); (16%uint63, 29%uint63); (16%uint63, 29%uint63); (25%uint63, 38%uint63); (25%uint63, 38%uint63); (41%uint63, 2%uint63); (50%uint63, 32%uint63); (63%uint63, 60%uint63); (50%uint63, 34%uint63); (50%uint63, 30%uint63); (48%uint63, 53%uint63); (50%uint63, 33%uint63); (50%uint63, 31%uint63); (48%uint63, 55%uint63); (41%uint63, 2%uint63); (48%uint63, 62%uint63); (47%uint63, 40%uint63); (44%uint63, 61%uint63); (48%uint63, 62%uint63); (44%uint63, 61%uint63); (50%uint63, 52%uint63); (25%uint63, 38%uint63); (47%uint63, 40%uint63); (47%uint63, 40%uint63); (25%uint63, 38%uint63); (16%uint63, 29%uint63); (44%uint63, 61%uint63); (50%uint63, 58%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (31%uint63, 4%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 7%uint63); (35%uint63, 8%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (30%uint63, 60%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (33%uint63, 6%uint63); (31%uint63, 46%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (39%uint63, 23%uint63); (35%uint63, 8%uint63); (40%uint63, 49%uint63); (40%uint63, 54%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (17%uint63, 26%uint63); (40%uint63, 58%uint63); (20%uint63, 29%uint63); (17%uint63, 26%uint63); (17%uint63, 26%uint63); (40%uint63, 59%uint63); (40%uint63, 63%uint63); (12%uint63, 22%uint63); (17%uint63, 26%uint63); (12%uint63, 22%uint63); (40%uint63, 63%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (4%uint63, 11%uint63); (14%uint63, 9%uint63); (6%uint63, 13%uint63); (7%uint63, 18%uint63); (21%uint63, 10%uint63); (8%uint63, 24%uint63); (40%uint63, 12%uint63); (15%uint63, 30%uint63); (16%uint63, 31%uint63); (26%uint63, 39%uint63); (19%uint63, 44%uint63); (17%uint63, 63%uint63); (14%uint63, 9%uint63); (22%uint63, 37%uint63); (23%uint63, 38%uint63); (20%uint63, 24%uint63); (51%uint63, 50%uint63); (27%uint63, 42%uint63); (40%uint63, 29%uint63); (14%uint63, 9%uint63); (40%uint63, 32%uint63); (40%uint63, 33%uint63); (25%uint63, 63%uint63); (28%uint63, 24%uint63); (43%uint63, 13%uint63); (40%uint63, 35%uint63); (40%uint63, 47%uint63); (49%uint63, 44%uint63); (51%uint63, 50%uint63); (51%uint63, 50%uint63); (52%uint63, 44%uint63); (53%uint63, 44%uint63); (45%uint63, 24%uint63); (55%uint63, 44%uint63); (46%uint63, 24%uint63); (34%uint63, 63%uint63); (36%uint63, 63%uint63); (61%uint63, 39%uint63); (14%uint63, 9%uint63); (48%uint63, 24%uint63); (41%uint63, 63%uint63); (21%uint63, 10%uint63); (51%uint63, 50%uint63); (40%uint63, 62%uint63); (40%uint63, 62%uint63); (49%uint63, 44%uint63); (40%uint63, 62%uint63); (56%uint63, 42%uint63); (61%uint63, 39%uint63); (54%uint63, 13%uint63); (57%uint63, 42%uint63); (58%uint63, 42%uint63); (21%uint63, 10%uint63); (59%uint63, 42%uint63); (40%uint63, 35%uint63); (40%uint63, 35%uint63); (40%uint63, 35%uint63); (40%uint63, 35%uint63); (48%uint63, 24%uint63); (43%uint63, 13%uint63); (49%uint63, 44%uint63); (51%uint63, 50%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 3%uint63); (5%uint63, 54%uint63); (6%uint63, 59%uint63); (45%uint63, 15%uint63); (7%uint63, 23%uint63); (8%uint63, 24%uint63); (46%uint63, 16%uint63); (47%uint63, 17%uint63); (48%uint63, 18%uint63); (49%uint63, 19%uint63); (50%uint63, 20%uint63); (51%uint63, 21%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (31%uint63, 59%uint63); (33%uint63, 59%uint63); (34%uint63, 59%uint63); (35%uint63, 59%uint63); (36%uint63, 59%uint63); (37%uint63, 59%uint63); (38%uint63, 59%uint63); (38%uint63, 59%uint63); (32%uint63, 59%uint63); (39%uint63, 59%uint63); (40%uint63, 59%uint63); (41%uint63, 59%uint63); (42%uint63, 59%uint63); (43%uint63, 59%uint63); (44%uint63, 59%uint63); (44%uint63, 59%uint63); (8%uint63, 25%uint63); (9%uint63, 24%uint63); (8%uint63, 26%uint63); (8%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 30%uint63); (8%uint63, 30%uint63); (10%uint63, 24%uint63); (11%uint63, 24%uint63); (12%uint63, 24%uint63); (13%uint63, 24%uint63); (14%uint63, 24%uint63); (14%uint63, 24%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (45%uint63, 15%uint63); (56%uint63, 62%uint63); (53%uint63, 60%uint63); (56%uint63, 62%uint63); (58%uint63, 16%uint63); (56%uint63, 62%uint63); (45%uint63, 15%uint63); (57%uint63, 60%uint63); (55%uint63, 60%uint63); (56%uint63, 62%uint63); (32%uint63, 59%uint63); (45%uint63, 15%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (39%uint63, 4%uint63); (42%uint63, 5%uint63); (15%uint63, 7%uint63); (16%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (42%uint63, 12%uint63); (42%uint63, 13%uint63); (42%uint63, 14%uint63); (17%uint63, 18%uint63); (20%uint63, 19%uint63); (21%uint63, 22%uint63); (55%uint63, 37%uint63); (56%uint63, 40%uint63); (58%uint63, 47%uint63); (43%uint63, 6%uint63); (44%uint63, 6%uint63); (59%uint63, 48%uint63); (60%uint63, 49%uint63); (46%uint63, 6%uint63); (50%uint63, 38%uint63); (51%uint63, 41%uint63); (29%uint63, 6%uint63); (52%uint63, 45%uint63); (52%uint63, 45%uint63); (30%uint63, 6%uint63); (42%uint63, 23%uint63); (42%uint63, 24%uint63); (34%uint63, 6%uint63); (35%uint63, 6%uint63); (36%uint63, 6%uint63); (42%uint63, 26%uint63); (42%uint63, 27%uint63); (42%uint63, 27%uint63); (16%uint63, 25%uint63); (53%uint63, 6%uint63); (39%uint63, 4%uint63); (16%uint63, 28%uint63); (54%uint63, 6%uint63); (39%uint63, 4%uint63); (42%uint63, 61%uint63); (42%uint63, 62%uint63); (54%uint63, 6%uint63); (42%uint63, 63%uint63); (16%uint63, 31%uint63); (16%uint63, 32%uint63); (16%uint63, 33%uint63); (60%uint63, 49%uint63); (60%uint63, 49%uint63); (60%uint63, 49%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (36%uint63, 6%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (21%uint63, 22%uint63); (21%uint63, 22%uint63); (21%uint63, 22%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_039_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF0RD_1RF1LE_0LD0RG_1RA0RD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF0LD_1LF1RE_0RD0LG_1LA0LD_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD0LC_1LE0RF_1RF1LC_---1RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD0RC_1RE0LF_1LF1RC_---1LG_1RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LB_1RA0RD_---1RF_1RC1RE_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RB_1LA0LD_---1LF_1LC1LE_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LB_1RA0RD_---1RF_1RC1RF_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RB_1LA0LD_---1LF_1LC1LF_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0RD_1RC1LE_0LD0RF_---1LG_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0LD_1LC1RE_0RD0LF_---1RG_0RC1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD0LB_1RA0LE_0RC1RF_0RD---_1LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD0RB_1LA0RE_0LC1LF_0LD---_1RB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_039_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LB_---0LA_0LF1RG_1RA1RC_1LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD1RB_---0RA_0RF1LG_1LA1LC_1RB0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1LE1LD_1RA1RF_0RG0LB_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1RE1RD_1LA1LF_0LG0RB_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LA1LB_0RF0RA_0LD0RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_1RA1RB_0LF0LA_0RD0LG_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LA1LB_0RF0RA_0LD0RG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_1RA1RB_0LF0LA_0RD0LG_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0RD_1LA1LB_0LB0RF_1RG0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0LD_1RA1RB_0RB0LF_1LG0RD_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_039_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RB0LD_0LE1LB_0LF1RG_1RC1LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LB0RD_0RE1RB_0RF1LG_1LC1RC_0LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0LD_0LB1LD_0RF1RD_1RG1LB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0RD_0RB1RD_0LF1LD_1LG1RB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LA1LE_0LD1RF_0RG0RC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1RA1RE_0RD1LF_0LG0LC_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LA1LE_0LD1RF_1RG0RC_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1RA1RE_0RD1LF_1LG0LC_---1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_15 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LA1LE_1RA1RF_1RG1LG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1RA1RE_1LA1LF_1LG1RG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA0RF_0LF1RA_0LF1LG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LA0LF_0RF1LA_0RF1RG_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA1LB_0LF1RA_0LF0LG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LA1RB_0RF1LA_0RF0RG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA1LB_0LF1RA_0LF1LG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LA1RB_0RF1LA_0RF1RG_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_039_19 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA1LF_1RF0RA_1RG0LC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LA1RF_1LF0LA_1LG0RC_---0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB1LE_1RF0LC_0RG1RD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB1RE_1LF0RC_0LG1LD_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_21 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF---_0RG0RF_0LG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF---_0LG0LF_0RG1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_22 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1LA0LF_0RG0LD_0RA0LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1RA0RF_0LG0RD_0LA0RC_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_23 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0RD_0RG1LB_1RF0LB_1LG1RD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0LD_0LG1RB_1LF0RB_1RG1LD_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0LB_1RF1LF_1RG0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0RB_1LF1RF_1LG0RC_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_25 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_0RF1RA_1RG0LG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_0LF1LA_1LG0RG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_26 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_0RG0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_0LG0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_27 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_0RG0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_0LG0RC_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_28 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_0RG0LC_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_0LG0RC_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_29 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_0RG0LC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_0LG0RC_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_30 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_0RG0LF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_0LG0RF_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_31 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1LB0LA_1RF1RA_1RG0LC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1RB0RA_1LF1LA_1LG0RC_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_32 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RC0LD_0LB1LE_1RF0LE_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LC0RD_0RB1RE_1LF0RE_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_33 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RC0LD_0LB1LE_1RF0LE_0RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LC0RD_0RB1RE_1LF0RE_0LA1LG_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_34 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LB1RE_0RG0LF_---1LG_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RB1LE_0LG0RF_---1RG_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_35 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LE1LD_1RF0LB_1RG1RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RE1RD_1LF0RB_1LG1LA_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_36 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_0RF1RA_1RG0LG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_0LF1LA_1LG0RG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_37 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_1RF1RA_0RG0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_1LF1LA_0LG0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_38 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_1RF1RA_0RG0LC_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_1LF1LA_0LG0RC_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_39 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_1RF1RA_0RG0LC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_1LF1LA_0LG0RC_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_40 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_1RF1RA_0RG0LF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_1LF1LA_0LG0RF_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_41 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE1LD_1LB0LA_1RF1RA_1RG0LC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE1RD_1RB0RA_1LF1LA_1LG0RC_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_42 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LB_1RD0LA_0RF0RG_1RA1LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RB_1LD0RA_0LF0LG_1LA1RA_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_43 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LE0LD_1LC1LG_1RF1RC_---1RA_0LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LB_1RE0RD_1RC1RG_1LF1LC_---1LA_0RA1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_44 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LE0LD_1RC1LF_1LD0LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LB_1RE0RD_1LC1RF_1RD0RB_1LG0LF_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_45 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LE1LD_1LA0RA_1RF1LG_---1RD_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LB_1RE1RD_1RA0LA_1LF1RG_---1LD_0RB0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_46 : ~halts (TM_from_str "1RB0RE_1LC0RC_0RD1RC_1LE1RF_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LC_0LD1LC_1RE1LF_1RF1RE_0LG0RE_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_47 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LB0LD_1RA1LD_0RF1RG_---0RB_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RB0RD_1LA1RD_0LF1LG_---0LB_0LD0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_48 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB1LE_0LD0RF_0RC1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RB1RE_0RD0LF_0LC1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_49 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB1LE_0LD0RF_1LG1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RB1RE_0RD0LF_1RG1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_50 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RD0LC_1RE0RA_0LF1RA_0LG1LG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LD0RC_1LE0LA_0RF1LA_0RG1RG_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_51 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LA_0RG0LE_0RF1LB_0LD0LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_0RF1RA_0LG0RE_0LF1RB_0RD0RC_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_52 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LB_1RB1RE_1RA0LF_1LG---_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RB_1LB1LE_1LA0RF_1RG---_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_039_53 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RE---_1RG0LF_1LE0LA_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1LE---_1LG0RF_1RE0RA_1LF0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_54 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LD_1LB0RA_1RF0LC_0LG1RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RD_1RB0LA_1LF0RC_0RG1LA_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_55 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LD_1LB0RA_1RF0LC_0LG1RA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RD_1RB0LA_1LF0RC_0RG1LA_---1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_56 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LD_1LB0RA_1RF0LC_1LG1RA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RD_1RB0LA_1LF0RC_1RG1LA_---1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_57 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LF_0RG1RB_0LC1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RF_0LG1LB_0RC1LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_58 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LG_0RF0LF_0RA---_0LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RG_0LF0RF_0LA---_0RC1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_59 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LF0LD_1LE1RA_1LB0RF_1RG1LD_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RF0RD_1RE1LA_1RB0LF_1LG1RD_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_60 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LE1LD_1LA1LC_1RG0LF_0LB1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RE1RD_1RA1RC_1LG0RF_0RB1RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_61 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LF_1LF1RA_0LA0RG_0RB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RF_1RF1LA_0RA0LG_0LB1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_62 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LF_1LF1RA_0LA0RG_0RC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RF_1RF1LA_0RA0LG_0LC1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_63 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LF_1LF1RA_0LA0RG_0RC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RF_1RF1LA_0RA0LG_0LC1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_64 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LF_1LF1RA_0LA0RG_0RC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RF_1RF1LA_0RA0LG_0LC1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_65 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LB_0LE0RD_1LA1RG_0RA1RF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RB_0RE0LD_1RA1LG_0LA1LF_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_66 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LB_0LE1LA_1LA1RG_0RA1RF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RB_0RE1RA_1RA1LG_0LA1LF_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_67 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_0LC0LB_1RF0RG_1RA0LF_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE0RD_0RC0RB_1LF0LG_1LA0RF_1LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_68 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE1LD_1LB0LC_0RA1RA_1RG0RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE1RD_1RB0RC_0LA1LA_1LG0LE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_69 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE1LD_1LB0LC_0RA1RA_1RG1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE1RD_1RB0RC_0LA1LA_1LG1RE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_70 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RG1LD_1RA0LF_1LF1RA_0LA0RC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LG1RD_1LA0RF_1RF1LA_0RA0LC_---1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_71 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RG1LD_1RA0LF_1LF1RA_0LA0RC_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LG1RD_1LA0RF_1RF1LA_0RA0LC_---1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_72 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0RD_0LE1LB_1LA1LD_1RG1RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0LD_0RE1RB_1RA1RD_1LG1LD_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_039_73 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1LB_1RD0RB_1RG1RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_1RC1RB_1LD0LB_1LG1LE_---0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_74 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE1LD_0LC0RG_0LF0LG_1RC1RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LE1RD_0RC0LG_0RF0RG_1LC1LA_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_75 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_76 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_77 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_78 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_79 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_80 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_81 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG1LD_1RE0LE_1LD1LB_1LC1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG1RD_1LE0RE_1RD1RB_1RC1LC_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_82 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD1LC_1RE0LA_1RA0LF_1RD1LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD1RC_1LE0RA_1LA0RF_1LD1RD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_039_83 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE1LD_1LE0RE_1RF0LB_0RA1RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE1RD_1RE0LE_1LF0RB_0LA1LD_1RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_84 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RB1LD_1RA0LF_1LF1RA_0LA0RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LB1RD_1LA0RF_1RF1LA_0RA0LA_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_85 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RB1LD_1RA0LF_1LF1RA_0LA0RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LB1RD_1LA0RF_1RF1LA_0RA0LD_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_86 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LB_1RA0LC_0RF1LF_1RD0LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1RB_1LA0RC_0LF1RF_1LD0RC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_87 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_1RA0LC_0RF1RD_---0RB_1RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1RC_1LA0RC_0LF1LD_---0LB_1LC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_039_88 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB0RC_1LD1RF_1LF0RD_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB0LC_1RD1LF_1RF0LD_---1RE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_89 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LC1LF_0RC0RD_0LB0LF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RC1RF_0LC0LD_0RB0RF_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_039_90 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LB_1LB0LE_0RC1RF_0RA---_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RB_1RB0RE_0LC1LF_0LA---_0RD1LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_91 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LA0LD_1LE1LA_1RA0RF_0RG0LD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RB_0RA0RD_1RE1RA_1LA0LF_0LG0RD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_92 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LA0LD_1LE1LA_1RA0RF_1RG0LD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RB_0RA0RD_1RE1RA_1LA0LF_1LG0RD_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_93 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RE0LD_1LE1LA_1RA1RF_0RG0LG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RB_0LE0RD_1RE1RA_1LA1LF_0LG0RG_---1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_94 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LD_1LE1LA_1RA1RF_0RG0LG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LD0RD_1RE1RA_1LA1LF_0LG0RG_---1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_95 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RA0LD_0LB0RF_0LC---_1RG1LE_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LA0RD_0RB0LF_0RC---_1LG1RE_0LA1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_039_96 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RA0LD_1LB0LA_1RA1RF_1RG0LA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LA0RD_1RB0RA_1LA1LF_1LG0RA_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_97 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RA0LD_1LB0LA_1RA1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LA0RD_1RB0RA_1LA1LF_1LG1LC_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_039_98 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RA0LD_1LB0LA_1RA1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LA0RD_1RB0RA_1LA1LF_1LG1LC_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_039_99 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RG0LD_1RA1LB_---0RF_0RA0LB_1RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LG0RD_1LA1RB_---0LF_0LA0RB_1LB1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
