(* FAR7_002.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 2/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (43%uint63, 26%uint63); (44%uint63, 27%uint63); (45%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (2%uint63, 39%uint63); (2%uint63, 42%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (32%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (33%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (38%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (62%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (54%uint63, 21%uint63); (2%uint63, 37%uint63); (56%uint63, 21%uint63); (2%uint63, 37%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (16%uint63, 21%uint63); (2%uint63, 15%uint63); (18%uint63, 21%uint63); (2%uint63, 17%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (36%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 30%uint63); (57%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (56%uint63, 21%uint63); (2%uint63, 62%uint63); (58%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 8%uint63); (2%uint63, 63%uint63); (2%uint63, 8%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (16%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (18%uint63, 7%uint63); (44%uint63, 4%uint63); (8%uint63, 12%uint63); (45%uint63, 6%uint63); (9%uint63, 16%uint63); (21%uint63, 11%uint63); (52%uint63, 10%uint63); (54%uint63, 13%uint63); (22%uint63, 29%uint63); (21%uint63, 20%uint63); (18%uint63, 15%uint63); (27%uint63, 40%uint63); (23%uint63, 38%uint63); (34%uint63, 43%uint63); (18%uint63, 19%uint63); (24%uint63, 50%uint63); (45%uint63, 14%uint63); (51%uint63, 57%uint63); (21%uint63, 28%uint63); (45%uint63, 17%uint63); (54%uint63, 26%uint63); (54%uint63, 32%uint63); (54%uint63, 37%uint63); (39%uint63, 50%uint63); (49%uint63, 40%uint63); (54%uint63, 31%uint63); (21%uint63, 46%uint63); (18%uint63, 55%uint63); (48%uint63, 50%uint63); (59%uint63, 40%uint63); (27%uint63, 40%uint63); (51%uint63, 57%uint63); (45%uint63, 25%uint63); (8%uint63, 12%uint63); (8%uint63, 12%uint63); (27%uint63, 40%uint63); (18%uint63, 33%uint63); (54%uint63, 58%uint63); (18%uint63, 60%uint63); (8%uint63, 12%uint63); (8%uint63, 12%uint63); (21%uint63, 20%uint63); (44%uint63, 35%uint63); (44%uint63, 36%uint63); (21%uint63, 46%uint63); (51%uint63, 57%uint63); (54%uint63, 58%uint63); (54%uint63, 56%uint63); (18%uint63, 47%uint63); (45%uint63, 30%uint63); (44%uint63, 41%uint63); (62%uint63, 50%uint63); (44%uint63, 42%uint63); (51%uint63, 57%uint63); (59%uint63, 40%uint63); (21%uint63, 20%uint63); (27%uint63, 40%uint63); (54%uint63, 56%uint63); (51%uint63, 57%uint63); (62%uint63, 50%uint63); (54%uint63, 58%uint63); (24%uint63, 50%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 22%uint63); (24%uint63, 6%uint63); (5%uint63, 40%uint63); (29%uint63, 7%uint63); (8%uint63, 44%uint63); (9%uint63, 45%uint63); (31%uint63, 10%uint63); (32%uint63, 11%uint63); (12%uint63, 45%uint63); (13%uint63, 45%uint63); (32%uint63, 14%uint63); (32%uint63, 15%uint63); (16%uint63, 45%uint63); (17%uint63, 45%uint63); (32%uint63, 18%uint63); (32%uint63, 19%uint63); (20%uint63, 45%uint63); (20%uint63, 45%uint63); (32%uint63, 19%uint63); (59%uint63, 23%uint63); (39%uint63, 36%uint63); (25%uint63, 40%uint63); (59%uint63, 27%uint63); (29%uint63, 26%uint63); (28%uint63, 45%uint63); (30%uint63, 40%uint63); (52%uint63, 34%uint63); (59%uint63, 33%uint63); (29%uint63, 35%uint63); (59%uint63, 41%uint63); (59%uint63, 42%uint63); (43%uint63, 40%uint63); (46%uint63, 45%uint63); (37%uint63, 45%uint63); (39%uint63, 63%uint63); (52%uint63, 38%uint63); (56%uint63, 45%uint63); (24%uint63, 6%uint63); (39%uint63, 36%uint63); (48%uint63, 40%uint63); (49%uint63, 40%uint63); (29%uint63, 47%uint63); (39%uint63, 36%uint63); (39%uint63, 36%uint63); (32%uint63, 60%uint63); (51%uint63, 45%uint63); (29%uint63, 53%uint63); (29%uint63, 54%uint63); (56%uint63, 45%uint63); (52%uint63, 50%uint63); (59%uint63, 61%uint63); (57%uint63, 45%uint63); (58%uint63, 45%uint63); (32%uint63, 19%uint63); (32%uint63, 60%uint63); (52%uint63, 62%uint63); (52%uint63, 62%uint63); (59%uint63, 23%uint63); (55%uint63, 45%uint63); (49%uint63, 40%uint63); (56%uint63, 45%uint63); (39%uint63, 63%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (13%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 10%uint63); (28%uint63, 12%uint63); (14%uint63, 41%uint63); (30%uint63, 19%uint63); (31%uint63, 32%uint63); (33%uint63, 42%uint63); (34%uint63, 43%uint63); (36%uint63, 46%uint63); (38%uint63, 48%uint63); (53%uint63, 55%uint63); (39%uint63, 49%uint63); (40%uint63, 50%uint63); (15%uint63, 41%uint63); (16%uint63, 41%uint63); (17%uint63, 41%uint63); (40%uint63, 50%uint63); (18%uint63, 41%uint63); (20%uint63, 41%uint63); (28%uint63, 22%uint63); (21%uint63, 41%uint63); (28%uint63, 23%uint63); (28%uint63, 24%uint63); (53%uint63, 60%uint63); (28%uint63, 26%uint63); (28%uint63, 27%uint63); (25%uint63, 41%uint63); (28%uint63, 29%uint63); (25%uint63, 41%uint63); (28%uint63, 35%uint63); (28%uint63, 37%uint63); (28%uint63, 37%uint63); (13%uint63, 44%uint63); (53%uint63, 60%uint63); (53%uint63, 60%uint63); (13%uint63, 45%uint63); (13%uint63, 54%uint63); (53%uint63, 60%uint63); (13%uint63, 51%uint63); (53%uint63, 60%uint63); (53%uint63, 60%uint63); (53%uint63, 60%uint63); (13%uint63, 52%uint63); (13%uint63, 56%uint63); (31%uint63, 32%uint63); (13%uint63, 47%uint63); (13%uint63, 57%uint63); (13%uint63, 10%uint63); (13%uint63, 58%uint63); (13%uint63, 54%uint63); (31%uint63, 32%uint63); (13%uint63, 63%uint63); (59%uint63, 55%uint63); (13%uint63, 51%uint63); (13%uint63, 58%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (4%uint63, 5%uint63); (11%uint63, 15%uint63); (52%uint63, 8%uint63); (43%uint63, 12%uint63); (52%uint63, 9%uint63); (6%uint63, 5%uint63); (59%uint63, 14%uint63); (60%uint63, 16%uint63); (52%uint63, 13%uint63); (10%uint63, 5%uint63); (45%uint63, 21%uint63); (61%uint63, 19%uint63); (45%uint63, 23%uint63); (18%uint63, 31%uint63); (45%uint63, 24%uint63); (52%uint63, 20%uint63); (17%uint63, 5%uint63); (45%uint63, 25%uint63); (61%uint63, 22%uint63); (30%uint63, 31%uint63); (45%uint63, 47%uint63); (32%uint63, 31%uint63); (33%uint63, 31%uint63); (34%uint63, 31%uint63); (52%uint63, 37%uint63); (52%uint63, 39%uint63); (52%uint63, 40%uint63); (52%uint63, 41%uint63); (26%uint63, 5%uint63); (35%uint63, 31%uint63); (27%uint63, 5%uint63); (28%uint63, 5%uint63); (29%uint63, 5%uint63); (36%uint63, 5%uint63); (52%uint63, 44%uint63); (61%uint63, 48%uint63); (52%uint63, 46%uint63); (61%uint63, 49%uint63); (61%uint63, 50%uint63); (61%uint63, 50%uint63); (52%uint63, 51%uint63); (42%uint63, 5%uint63); (61%uint63, 62%uint63); (38%uint63, 5%uint63); (61%uint63, 55%uint63); (54%uint63, 31%uint63); (45%uint63, 47%uint63); (45%uint63, 47%uint63); (45%uint63, 47%uint63); (60%uint63, 16%uint63); (52%uint63, 8%uint63); (52%uint63, 41%uint63); (53%uint63, 5%uint63); (45%uint63, 25%uint63); (52%uint63, 51%uint63); (52%uint63, 51%uint63); (52%uint63, 51%uint63); (56%uint63, 5%uint63); (57%uint63, 5%uint63); (58%uint63, 5%uint63); (45%uint63, 47%uint63); (52%uint63, 46%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 33%uint63); (6%uint63, 32%uint63); (5%uint63, 9%uint63); (8%uint63, 33%uint63); (5%uint63, 10%uint63); (5%uint63, 11%uint63); (12%uint63, 38%uint63); (13%uint63, 39%uint63); (14%uint63, 40%uint63); (15%uint63, 33%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (21%uint63, 54%uint63); (22%uint63, 55%uint63); (23%uint63, 56%uint63); (24%uint63, 33%uint63); (25%uint63, 33%uint63); (26%uint63, 33%uint63); (5%uint63, 27%uint63); (5%uint63, 28%uint63); (5%uint63, 28%uint63); (29%uint63, 59%uint63); (29%uint63, 59%uint63); (26%uint63, 33%uint63); (34%uint63, 31%uint63); (45%uint63, 57%uint63); (34%uint63, 35%uint63); (42%uint63, 32%uint63); (7%uint63, 37%uint63); (45%uint63, 57%uint63); (5%uint63, 43%uint63); (47%uint63, 32%uint63); (34%uint63, 48%uint63); (34%uint63, 49%uint63); (34%uint63, 50%uint63); (53%uint63, 33%uint63); (36%uint63, 33%uint63); (41%uint63, 40%uint63); (5%uint63, 52%uint63); (7%uint63, 46%uint63); (63%uint63, 32%uint63); (44%uint63, 33%uint63); (45%uint63, 57%uint63); (45%uint63, 57%uint63); (45%uint63, 57%uint63); (26%uint63, 33%uint63); (60%uint63, 40%uint63); (5%uint63, 58%uint63); (34%uint63, 50%uint63); (34%uint63, 50%uint63); (34%uint63, 50%uint63); (45%uint63, 57%uint63); (51%uint63, 56%uint63); (34%uint63, 50%uint63); (62%uint63, 33%uint63); (5%uint63, 52%uint63); (5%uint63, 58%uint63); (61%uint63, 33%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (8%uint63, 3%uint63); (4%uint63, 30%uint63); (5%uint63, 32%uint63); (10%uint63, 33%uint63); (11%uint63, 33%uint63); (12%uint63, 34%uint63); (13%uint63, 35%uint63); (8%uint63, 6%uint63); (14%uint63, 36%uint63); (8%uint63, 7%uint63); (8%uint63, 9%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (18%uint63, 33%uint63); (21%uint63, 42%uint63); (8%uint63, 15%uint63); (8%uint63, 19%uint63); (8%uint63, 20%uint63); (23%uint63, 43%uint63); (24%uint63, 44%uint63); (22%uint63, 33%uint63); (8%uint63, 26%uint63); (25%uint63, 33%uint63); (27%uint63, 33%uint63); (8%uint63, 28%uint63); (29%uint63, 46%uint63); (8%uint63, 28%uint63); (29%uint63, 46%uint63); (27%uint63, 33%uint63); (38%uint63, 31%uint63); (54%uint63, 60%uint63); (38%uint63, 39%uint63); (40%uint63, 61%uint63); (38%uint63, 51%uint63); (38%uint63, 57%uint63); (38%uint63, 58%uint63); (49%uint63, 61%uint63); (10%uint63, 37%uint63); (54%uint63, 60%uint63); (45%uint63, 33%uint63); (47%uint63, 36%uint63); (38%uint63, 58%uint63); (38%uint63, 58%uint63); (38%uint63, 58%uint63); (8%uint63, 41%uint63); (38%uint63, 58%uint63); (53%uint63, 33%uint63); (63%uint63, 61%uint63); (50%uint63, 33%uint63); (8%uint63, 52%uint63); (54%uint63, 60%uint63); (59%uint63, 36%uint63); (8%uint63, 55%uint63); (10%uint63, 48%uint63); (56%uint63, 44%uint63); (27%uint63, 33%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (62%uint63, 33%uint63); (54%uint63, 60%uint63); (38%uint63, 39%uint63); (8%uint63, 55%uint63); (50%uint63, 33%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_002_00 : ~halts (TM_from_str "1RB---_0RC1LB_1LA0RD_1RG0LE_0LF0LD_1LD0LB_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RB_1RA0LD_1LG0RE_0RF0RD_1RD0RB_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_01 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RE_1RB0RA_1RD0LF_0LG0LE_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LE_1LB0LA_1LD0RF_0RG0RE_1RE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_02 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RB_1LE0RG_0LF1LD_0LG0LE_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0LB_1RE0LG_0RF1RD_0RG0RE_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RA_1RE0RG_1LF1RD_1RC0LF_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LA_1LE0LG_1RF1LD_1LC0RF_0RC0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_04 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LD_0LE0RA_1LF0LC_1RG0LE_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RD_0RE0LA_1RF0RC_1LG0RE_1RC1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_0RE0LF_0LF0RG_0LB0LG_1RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_0LE0RF_0RF0LG_0RB0RG_1LA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RA_1RE0RG_1LF1RD_1RC0LF_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LA_1LE0LG_1RF1LD_1LC0RF_0RC0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_0LE0RC_1RA1LF_0LE0LD_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_0RE0LC_1LA1RF_0RE0RD_1LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_08 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RC_1LE0RG_1RB0LF_1LD0LE_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LC_1RE0LG_1LB0RF_1RD0RE_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_09 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LD_0LE0RA_1LF0LC_1RG0LE_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RD_0RE0LA_1RF0RC_1LG0RE_1RC1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LC_0LE1LF_1RA0RF_1LG0RG_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RC_0RE1RF_1LA0LF_1RG0LG_1LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_11 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_1RE0RB_1LD0RD_0LC0RG_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_1LE0LB_1RD0LD_0RC0LG_1RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_12 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LF_1RE0RB_1LC0RA_0RG1LG_0LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RF_1LE0LB_1RC0LA_0LG1RG_0RE0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_13 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LC_0LE0LE_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RC_0RE0RE_1LG1RF_0RE0RG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_14 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LC_0LE0RE_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RC_0RE0LE_1LG1RF_0RE0RG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_15 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LC_0RE0LE_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RC_0LE0RE_1LG1RF_0RE0RG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_16 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LC_0RE0RE_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RC_0LE0LE_1LG1RF_0RE0RG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_17 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LE_0LE0LF_1LF1LD_1RB0RG_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RE_0RE0RF_1RF1RD_1LB0LG_1LF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_18 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LE_0LE0LF_1LF1LD_1RB0RG_1RF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RE_0RE0RF_1RF1RD_1LB0LG_1LF1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_19 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LE_0LE0LF_1LF1LD_1RB0RG_1RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RE_0RE0RF_1RF1RD_1LB0LG_1LF1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_20 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_0LE0LF_1RF1LD_1RB0RE_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_0RE0RF_1LF1RD_1LB0LE_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_21 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_0LE0LF_1RF1LD_1RB0RE_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_0RE0RF_1LF1RD_1LB0LE_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_22 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_0LE0LF_1RF1LD_1RB0RE_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_0RE0RF_1LF1RD_1LB0LE_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_23 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_0LE0LF_1RF1LD_1RB0RE_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_0RE0RF_1LF1RD_1LB0LE_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_24 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LD_1LE1LG_1RB0RF_1RE1LG_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RD_1RE1RG_1LB0LF_1LE1RG_0RD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_25 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LD_1LE1LG_1RB1RF_0RE1LC_0RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RD_1RE1RG_1LB1LF_0LE1RC_0LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_26 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RG_1LE0RA_0LF0LE_1LG0LB_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LB_0LD0LG_1RE0LA_0RF0RE_1RG0RB_1LC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_27 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LG_1LE0RA_1RA0LF_1LG0RB_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RG_1RE0LA_1LA0RF_1RG0LB_0RE0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_28 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RG_1RE0RB_1LF0RE_0LG1RE_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LG_1LE0LB_1RF0LE_0RG1LE_0LA0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_29 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RG_1RE0RG_1LF0RE_0LG1RE_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LG_1LE0LG_1RF0LE_0RG1LE_0LA0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_30 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RA_0RE0LG_1LA1LF_0LD0RD_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LA_0LE0RG_1RA1RF_0RD0LD_0RF0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_31 : ~halts (TM_from_str "1RB---_0RC1RD_0LD1LC_1RE0LG_1RF0RA_1LC0LE_1LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LD_0RD1RC_1LE0RG_1LF0LA_1RC0RE_1RB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_32 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RD_0RG0LE_1RC0LF_1LB1LE_0LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LD_0LG0RE_1LC0RF_1RB1RE_0RE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_33 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_0LE0LG_1RB0LF_1RG0LD_1LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_0RE0RG_1LB0RF_1LG0RD_1RD0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_34 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LA_0LE0LG_1RG1RA_1LD0RE_0RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RA_0RE0RG_1LG1LA_1RD0LE_0LB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_35 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_0LE1RA_1LG0LF_1LC0RD_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RE_0RE1LA_1RG0RF_1RC0LD_0RC0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_36 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE1RA_0LG1LF_0LE0RD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE1LA_0RG1RF_0RE0LD_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_37 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LA_1LE1RA_0LG1LF_0LE0RD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RA_1RE1LA_0RG1RF_0RE0LD_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_38 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_0LE1LG_1RB0LF_0LD0RE_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_0RE1RG_1LB0RF_0RD0LE_0RE1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_39 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE0RE_0LG1LF_0LE0RD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE0LE_0RG1RF_0RE0LD_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_40 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_1LE1RA_0LG1LF_0LE0RD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_1RE1LA_0RG1RF_0RE0LD_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_41 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RA_0LE0LG_1RA1LF_0LD0LC_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LA_0RE0RG_1LA1RF_0RD0RC_0RC0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_42 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_0LE0RD_1LB1LF_0LG0LG_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_0RE0LD_1RB1RF_0RG0RG_1RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_43 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_0LE0RD_1LB1LF_1RE0LG_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_0RE0LD_1RB1RF_1LE0RG_1RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_44 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LD_1LE0RB_1LC0LF_1LB0RB_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RD_1RE0LB_1RC0RF_1RB0LB_0LF1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_45 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1LE0RB_1RG0LF_0LD0LE_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_1RE0LB_1LG0RF_0RD0RE_0RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_46 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE1LF_1LF0LD_1RF0RB_0LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_1RE1RF_1RF0RD_1LF0LB_0RC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_47 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RC_1LE0RB_1RG0LF_0LD0LE_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LC_1RE0LB_1LG0RF_0RD0RE_1RC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_48 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LE_1RF0LD_1RE0LG_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RE_1LF0RD_1LE0RG_1LC0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_49 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LE_1RF0LD_1RF0LG_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RE_1LF0RD_1LF0RG_1LC0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_50 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RB_1LE0RB_0LF0LD_1RA1LD_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LB_1RE0LB_0RF0RD_1LA1RD_0LE0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_51 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_1LE0LG_1RC0LF_0LD1LE_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LE_1RE0RG_1LC0RF_0RD1RE_1LE0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_52 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RE0RC_0RF0LF_0LB0RG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RC_0LE0LC_0LF0RF_0RB0LG_0LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_53 : ~halts (TM_from_str "1RB---_1LC0LB_0LE0LD_1LB1RA_1LF0RA_1RG0RF_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RB_0RE0RD_1RB1LA_1RF0LA_1LG0LF_0LD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_54 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LD_1LB0RE_1RF0LA_1LD0RG_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RD_1RB0LE_1LF0RA_1RD0LG_0LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_55 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0RB_1RE0RD_1LF0RG_0LB0LE_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0LB_1LE0LD_1RF0LG_0RB0RE_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_56 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_0LB0LE_1LD1RF_1LG0RA_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_0RB0RE_1RD1LF_1RG0LA_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_57 : ~halts (TM_from_str "1RB---_1LC0LC_1LD0LB_0LE0RF_1LF0RA_1RD1RG_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1RD0RB_0RE0LF_1RF0LA_1LD1LG_1LD0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_58 : ~halts (TM_from_str "1RB---_1LC0LC_1LD0LB_0LE0RG_1LF0RA_1RD0RE_1RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1RD0RB_0RE0LG_1RF0LA_1LD0LE_1LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_59 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LB_1RE0LE_0RA0RF_0RG1LA_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RB_1LE0RE_0LA0LF_0LG1RA_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_60 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0RF1RE_1RG0RB_1LF0LB_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0LF1LE_1LG0LB_1RF0RB_0RA0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_61 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LC0LE_0RF0RC_1RB1RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RC0RE_0LF0LC_1LB1LG_1LF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_62 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LC0LE_1RF0RC_0LG1RG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RC0RE_1LF0LC_0RG1LG_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_63 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB0RE_1RD0RF_0LG1RE_0LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RD_1RB0LE_1LD0LF_0RG1LE_0RG0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_64 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0LD_1LB1RA_1LC0RF_1RE0RG_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RE_1LC0RD_1RB1LA_1RC0LF_1LE0LG_1RA0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_65 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0LD_1LB1RA_1LC0RF_1RE0RG_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RE_1LC0RD_1RB1LA_1RC0LF_1LE0LG_1LE0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_66 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LD_1LE0RF_0LB0LB_0RG0RA_1RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RE_1LD0RD_1RE0LF_0RB0RB_0LG0LA_1LD1LG") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_67 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LC_0RE0LB_1RF1LE_0RG0RD_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1RD0RC_0LE0RB_1LF1RE_0LG0LD_1RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_68 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RC_1RF1RG_0RA0RC_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE1LC_1LF1LG_0LA0LC_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_69 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RC_1RF1RG_0RA0RC_1RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE1LC_1LF1LG_0LA0LC_1LB1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_70 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RC_1RF1RG_0RA0RC_1RB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE1LC_1LF1LG_0LA0LC_1LB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_71 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RB1RE_1RD0RG_0RA0RE_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_1LB1LE_1LD0LG_0LA0LE_0RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_72 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RB1RE_1RD0RG_0RD0RE_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_1LB1LE_1LD0LG_0LD0LE_0RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_73 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RB1RE_1RD0RG_1RG0RC_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_1LB1LE_1LD0LG_1LG0LC_0RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_74 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RB1RE_1RD0RG_1RG0RE_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_1LB1LE_1LD0LG_1LG0LE_0RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_75 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LD_0LE1LF_1RA0LB_1LD0RG_0RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LD1RD_0RE1RF_1LA0RB_1RD0LG_0LC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_76 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB0RG_0LC0RA_1LD1RA_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB0LG_0RC0LA_1RD1LA_0LD0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_77 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB0RG_0LC0RA_1LD1RA_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB0LG_0RC0LA_1RD1LA_0LD1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_78 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_0LB0RC_1LB1RG_0LE0RF_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_0RB0LC_1RB1LG_0RE0LF_1RC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_79 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_0LB0RC_1LB1RG_0LE1LB_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_0RB0LC_1RB1LG_0RE1RB_1RC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_80 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_0LG0RC_1LB1RG_0LE0RF_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_0RG0LC_1RB1LG_0RE0LF_1RC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_81 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_0LG0RC_1LB1RG_0LE1LB_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_0RG0LC_1RB1LG_0RE1RB_1RC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_82 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0RG_1RG0RA_1LD0RC_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1RD_0RB0LG_1LG0LA_1RD0LC_1LB1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_83 : ~halts (TM_from_str "1RB---_1LC0LF_1RG0RD_0RE1RD_1LA0LB_1LB1LF_1RE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RF_1LG0LD_0LE1LD_1RA0RB_1RB1RF_1LE1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_84 : ~halts (TM_from_str "1RB---_1LC0LG_0LF0RD_1RC1RE_1RC0RA_1RD1LB_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_0RF0LD_1LC1LE_1LC0LA_1LD1RB_0RE0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_85 : ~halts (TM_from_str "1RB---_1LC0LG_0LF0RD_1RC1RE_1RC0RA_1RE1LB_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_0RF0LD_1LC1LE_1LC0LA_1LE1RB_0RE0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_86 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RA1RC_1RC1RF_0LB1LB_0LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1LA1LC_1LC1LF_0RB1RB_0RF0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_87 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RF0RC_0LF1RB_1RA0LG_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1LF0LC_0RF1LB_1LA0RG_0RE1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_88 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1LE0RD_0LB0RF_1LA1RG_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_1RE0LD_0RB0LF_1RA1LG_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_89 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1LE0RD_0LB0RF_1RB1RG_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_1RE0LD_0RB0LF_1LB1LG_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_002_90 : ~halts (TM_from_str "1RB---_1LC0LG_1RG1RD_0RA1RE_1LF0LG_1LB0LF_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0RG_1LG1LD_0LA1LE_1RF0RG_1RB0RF_1RC0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_91 : ~halts (TM_from_str "1RB---_1LC0RA_0LF1RD_1RC0RE_0RB1RC_0LG0LB_1LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LA_0RF1LD_1LC0LE_0LB1LC_0RG0RB_1RD1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_92 : ~halts (TM_from_str "1RB---_1LC0RA_1LF0LD_1RE0LB_0RF0RC_1RG0RD_0RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LA_1RF0RD_1LE0RB_0LF0LC_1LG0LD_0LB1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_93 : ~halts (TM_from_str "1RB---_1LC0RB_0LD0RD_1RA0LE_0LF0LG_1LB1LF_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LB_0RD0LD_1LA0RE_0RF0RG_1RB1RF_1LG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_002_94 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LC_0LE0LF_1RA1RF_0RG0LD_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RC_0RE0RF_1LA1LF_0LG0RD_0RA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_95 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1LD_1LF0RA_1RB1RG_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_0LF0RD_0RE1RD_1RF0LA_1LB1LG_0LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_96 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1LD_1LF0RF_1RB1RG_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_0LF0RD_0RE1RD_1RF0LF_1LB1LG_0LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_002_97 : ~halts (TM_from_str "1RB---_1LC0RC_1RA1RD_0LE0RE_1LF1LE_0LC0RG_0RB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LA1LD_0RE0LE_1RF1RE_0RC0LG_0LB1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_98 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LF_0RG1RA_0LC1LD_0RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RB0RF_0LG1LA_0RC1RD_0LD0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_002_99 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LG_0RB1RF_0LF1RA_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RB0RG_0LB1LF_0RF1LA_0RC1RD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
