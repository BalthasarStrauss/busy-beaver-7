(* FAR7_018.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 18/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (22%uint63, 4%uint63); (23%uint63, 5%uint63); (7%uint63, 11%uint63); (8%uint63, 12%uint63); (17%uint63, 15%uint63); (26%uint63, 9%uint63); (28%uint63, 10%uint63); (13%uint63, 16%uint63); (14%uint63, 18%uint63); (35%uint63, 32%uint63); (37%uint63, 33%uint63); (50%uint63, 19%uint63); (51%uint63, 20%uint63); (39%uint63, 34%uint63); (46%uint63, 40%uint63); (23%uint63, 21%uint63); (48%uint63, 41%uint63); (25%uint63, 24%uint63); (29%uint63, 27%uint63); (30%uint63, 61%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (48%uint63, 41%uint63); (51%uint63, 36%uint63); (22%uint63, 4%uint63); (48%uint63, 41%uint63); (22%uint63, 4%uint63); (51%uint63, 38%uint63); (28%uint63, 31%uint63); (44%uint63, 18%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (39%uint63, 34%uint63); (23%uint63, 42%uint63); (52%uint63, 45%uint63); (23%uint63, 43%uint63); (58%uint63, 49%uint63); (23%uint63, 54%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (56%uint63, 61%uint63); (57%uint63, 61%uint63); (51%uint63, 47%uint63); (48%uint63, 41%uint63); (23%uint63, 53%uint63); (62%uint63, 27%uint63); (23%uint63, 55%uint63); (48%uint63, 41%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (51%uint63, 38%uint63); (57%uint63, 61%uint63); (30%uint63, 61%uint63); (57%uint63, 61%uint63); (28%uint63, 59%uint63); (28%uint63, 60%uint63); (51%uint63, 38%uint63); (44%uint63, 18%uint63); (44%uint63, 18%uint63); (37%uint63, 33%uint63); (51%uint63, 38%uint63); (39%uint63, 34%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (20%uint63, 30%uint63); (12%uint63, 3%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (12%uint63, 11%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (21%uint63, 3%uint63); (21%uint63, 3%uint63); (55%uint63, 31%uint63); (56%uint63, 32%uint63); (57%uint63, 33%uint63); (59%uint63, 34%uint63); (61%uint63, 35%uint63); (62%uint63, 36%uint63); (62%uint63, 37%uint63); (62%uint63, 38%uint63); (62%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (49%uint63, 30%uint63); (51%uint63, 30%uint63); (51%uint63, 30%uint63); (12%uint63, 45%uint63); (54%uint63, 3%uint63); (12%uint63, 46%uint63); (54%uint63, 3%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 11%uint63); (58%uint63, 3%uint63); (60%uint63, 3%uint63); (63%uint63, 3%uint63); (12%uint63, 39%uint63); (63%uint63, 3%uint63); (12%uint63, 40%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (12%uint63, 41%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (6%uint63, 18%uint63); (6%uint63, 20%uint63); (11%uint63, 38%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (10%uint63, 24%uint63); (10%uint63, 25%uint63); (5%uint63, 19%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (10%uint63, 26%uint63); (6%uint63, 28%uint63); (10%uint63, 27%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (14%uint63, 38%uint63); (15%uint63, 38%uint63); (16%uint63, 38%uint63); (17%uint63, 38%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (5%uint63, 33%uint63); (6%uint63, 31%uint63); (5%uint63, 33%uint63); (32%uint63, 38%uint63); (34%uint63, 38%uint63); (34%uint63, 38%uint63); (53%uint63, 41%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 42%uint63); (54%uint63, 48%uint63); (5%uint63, 52%uint63); (5%uint63, 52%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (6%uint63, 31%uint63); (5%uint63, 39%uint63); (5%uint63, 40%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (6%uint63, 57%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (18%uint63, 59%uint63); (19%uint63, 60%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (20%uint63, 61%uint63); (21%uint63, 63%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (5%uint63, 34%uint63); (35%uint63, 63%uint63); (36%uint63, 63%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 33%uint63); (36%uint63, 63%uint63); (8%uint63, 33%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 34%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (43%uint63, 44%uint63); (48%uint63, 63%uint63); (49%uint63, 63%uint63); (49%uint63, 63%uint63); (4%uint63, 58%uint63); (4%uint63, 58%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (5%uint63, 34%uint63); (42%uint63, 53%uint63); (42%uint63, 54%uint63); (42%uint63, 55%uint63); (8%uint63, 45%uint63); (42%uint63, 56%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (22%uint63, 9%uint63); (32%uint63, 13%uint63); (10%uint63, 19%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (32%uint63, 13%uint63); (10%uint63, 23%uint63); (10%uint63, 37%uint63); (10%uint63, 45%uint63); (10%uint63, 46%uint63); (10%uint63, 48%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (10%uint63, 48%uint63); (11%uint63, 31%uint63); (58%uint63, 33%uint63); (59%uint63, 34%uint63); (60%uint63, 35%uint63); (61%uint63, 36%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (10%uint63, 48%uint63); (15%uint63, 38%uint63); (15%uint63, 39%uint63); (15%uint63, 40%uint63); (15%uint63, 41%uint63); (11%uint63, 31%uint63); (16%uint63, 54%uint63); (16%uint63, 55%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63); (61%uint63, 52%uint63); (61%uint63, 53%uint63); (61%uint63, 53%uint63); (11%uint63, 31%uint63); (11%uint63, 31%uint63); (12%uint63, 42%uint63); (11%uint63, 31%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (15%uint63, 41%uint63); (15%uint63, 41%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (61%uint63, 36%uint63); (61%uint63, 36%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (42%uint63, 34%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (45%uint63, 37%uint63); (45%uint63, 37%uint63); (11%uint63, 60%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (16%uint63, 25%uint63); (16%uint63, 25%uint63); (16%uint63, 25%uint63); (16%uint63, 25%uint63); (16%uint63, 25%uint63); (20%uint63, 29%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (11%uint63, 52%uint63); (54%uint63, 23%uint63); (55%uint63, 23%uint63); (56%uint63, 23%uint63); (57%uint63, 23%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (12%uint63, 3%uint63); (59%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (17%uint63, 9%uint63); (19%uint63, 10%uint63); (59%uint63, 24%uint63); (23%uint63, 13%uint63); (27%uint63, 16%uint63); (22%uint63, 14%uint63); (4%uint63, 11%uint63); (59%uint63, 29%uint63); (38%uint63, 21%uint63); (28%uint63, 20%uint63); (59%uint63, 33%uint63); (4%uint63, 32%uint63); (31%uint63, 25%uint63); (4%uint63, 34%uint63); (50%uint63, 30%uint63); (59%uint63, 44%uint63); (4%uint63, 39%uint63); (4%uint63, 15%uint63); (59%uint63, 37%uint63); (51%uint63, 35%uint63); (42%uint63, 36%uint63); (4%uint63, 18%uint63); (4%uint63, 45%uint63); (59%uint63, 24%uint63); (59%uint63, 52%uint63); (4%uint63, 47%uint63); (19%uint63, 62%uint63); (59%uint63, 24%uint63); (19%uint63, 63%uint63); (59%uint63, 53%uint63); (58%uint63, 43%uint63); (59%uint63, 54%uint63); (4%uint63, 26%uint63); (19%uint63, 63%uint63); (55%uint63, 46%uint63); (56%uint63, 48%uint63); (4%uint63, 60%uint63); (59%uint63, 61%uint63); (59%uint63, 24%uint63); (19%uint63, 63%uint63); (58%uint63, 57%uint63); (19%uint63, 63%uint63); (58%uint63, 57%uint63); (56%uint63, 48%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63); (59%uint63, 54%uint63); (4%uint63, 60%uint63); (4%uint63, 60%uint63); (59%uint63, 61%uint63); (4%uint63, 49%uint63); (4%uint63, 11%uint63); (19%uint63, 63%uint63); (59%uint63, 24%uint63); (27%uint63, 16%uint63); (27%uint63, 16%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (19%uint63, 3%uint63); (19%uint63, 9%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (16%uint63, 8%uint63); (18%uint63, 10%uint63); (24%uint63, 12%uint63); (19%uint63, 26%uint63); (27%uint63, 14%uint63); (20%uint63, 13%uint63); (19%uint63, 31%uint63); (38%uint63, 21%uint63); (19%uint63, 33%uint63); (28%uint63, 22%uint63); (4%uint63, 34%uint63); (30%uint63, 23%uint63); (4%uint63, 35%uint63); (4%uint63, 11%uint63); (4%uint63, 41%uint63); (19%uint63, 44%uint63); (51%uint63, 29%uint63); (53%uint63, 32%uint63); (4%uint63, 15%uint63); (43%uint63, 36%uint63); (19%uint63, 37%uint63); (4%uint63, 17%uint63); (4%uint63, 46%uint63); (19%uint63, 50%uint63); (4%uint63, 48%uint63); (19%uint63, 26%uint63); (19%uint63, 54%uint63); (19%uint63, 26%uint63); (18%uint63, 60%uint63); (18%uint63, 61%uint63); (58%uint63, 40%uint63); (19%uint63, 52%uint63); (4%uint63, 25%uint63); (55%uint63, 47%uint63); (19%uint63, 59%uint63); (18%uint63, 62%uint63); (57%uint63, 49%uint63); (4%uint63, 48%uint63); (19%uint63, 26%uint63); (57%uint63, 49%uint63); (18%uint63, 63%uint63); (58%uint63, 56%uint63); (18%uint63, 63%uint63); (58%uint63, 56%uint63); (19%uint63, 26%uint63); (4%uint63, 39%uint63); (19%uint63, 52%uint63); (4%uint63, 42%uint63); (19%uint63, 26%uint63); (4%uint63, 48%uint63); (19%uint63, 59%uint63); (4%uint63, 48%uint63); (4%uint63, 45%uint63); (19%uint63, 26%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_018_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE1LA_1LA0LB_1RB0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE1RA_1RA0RB_1LB0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_0LB1LE_1LA0RE_1RG1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_0RB1RE_1RA0LE_1LG1LA_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_0LC0LC_0RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_0RC0RC_0LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_0LC0LC_1RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_0RC0RC_1LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_0LC0RD_0RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_0RC0LD_0LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_0LC0RD_1RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_0RC0LD_1LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_1RD0LC_0RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_1LD0RC_0LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_1RD0LC_1RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_1LD0RC_1LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LB1LE_1RF0LC_1RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1LD_1RB1RE_1LF0RC_1LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RA_1RE1LB_0RB1RC_0RG0RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LA_1LE1RB_0LB1LC_0LG0LD_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD1LD_1RE1LB_0RA1LF_---0LC_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RD1RD_1LE1RB_0LA1RF_---0RC_0LF0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_15 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RF0RD_1RC1LE_1RF0LC_1RA1LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LF0LD_1LC1RE_1LF0RC_1LA1RA_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_16 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD0RA_1LE1RD_1RD1LF_1LB0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD0LA_1RE1LD_1LD1RF_1RB0RC_---1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_17 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1LB_1RE0LF_1RA0RA_1LB1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1RB_1LE0RF_1LA0LA_1RB1RE_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_18 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LE0RA_1RE---_1LF0LE_1RC0LC_0RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RE0LA_1LE---_1RF0RE_1LC0RC_0LE0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_19 : ~halts (TM_from_str "1RB0LD_1LC1LA_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_20 : ~halts (TM_from_str "1RB0LD_1LC1LA_0RF0RD_1RC1LE_0RB0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_0LF0LD_1LC1RE_0LB0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_21 : ~halts (TM_from_str "1RB0LD_1LC1LA_0RF0RD_1RC1LE_1RB0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_0LF0LD_1LC1RE_1LB0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_22 : ~halts (TM_from_str "1RB0LD_1LC1LA_0RF1RD_1LE0LA_0LB0RE_1LE1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_0LF1LD_1RE0RA_0RB0LE_1RE1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_23 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RA0LD_1RE1LG_1RF---_0RC0RE_0RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_1LA0RD_1LE1RG_1LF---_0LC0LE_0LB0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_24 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RA0LD_1RE1LG_1RF---_0RC0RE_1RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RA_1LA0RD_1LE1RG_1LF---_0LC0LE_1LB0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_25 : ~halts (TM_from_str "1RB0LD_1LC1LB_1LE0LD_1LA0RE_1RD0RF_1RG1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RB_1RE0RD_1RA0LE_1LD0LF_1LG1LE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_26 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE0LD_1LB0LG_0RA0RF_---1RG_1LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE0RD_1RB0RG_0LA0LF_---1LG_1RE1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_27 : ~halts (TM_from_str "1RB0LD_1LC1LC_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RC_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_28 : ~halts (TM_from_str "1RB0LD_1LC1LC_1RA0LD_1RE1LG_1RF---_0RC0RE_1RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RC_1LA0RD_1LE1RG_1LF---_0LC0LE_1LB0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_29 : ~halts (TM_from_str "1RB0LD_1LC1LD_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RD_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_30 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE1RA_0LE1LE_1LB0RF_0RG0RC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE1LA_0RE1RE_1RB0LF_0LG0LC_---1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_31 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RE_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_32 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RD0LB_0RE0RC_0LA1RF_1RC0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LD0RB_0LE0LC_0RA1LF_1LC0LG_1LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_33 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_34 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RE1LD_1RA0LC_0RE1RF_1RG---_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LA_1LE1RD_1LA0RC_0LE1LF_1LG---_0LA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_35 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LB_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_36 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RG1LD_0RE0LE_0RC1LF_0LB0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LB_1LG1RD_0LE0RE_0LC1RF_0RB0LG_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_37 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LC_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_38 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LE1LD_0LB0RA_1RF0RG_1RE1RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LC_1RE1RD_0RB0LA_1LF0LG_1LE1LF_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_39 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1RA_---1RE_1LF0RG_1LC0LE_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LC_1LE1LA_---1LE_1RF0LG_1RC0RE_0LD1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_40 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LD_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_41 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LE_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_42 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RG0RA_1LE1LF_1LA0RE_0LB1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LE_1LG0LA_1RE1RF_1RA0LE_0RB1RF_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_43 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE0RG_1LA0RA_1LD0RB_1LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LF_---1RD_0RE0LG_1RA0LA_1RD0LB_1RE1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_44 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1RA_1LA1LE_1LD0LG_1RG0RB_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LF_---1LA_1RA1RE_1RD0RG_1LG0LB_0LE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_45 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RF0RD_1RC1LE_0LD0LC_1RA0RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LF0LD_1LC1RE_0RD0RC_1LA0LG_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_46 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_47 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RC_1LE0RC_1LA0LE_0RA0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LD0LC_1RE0LC_1RA0RE_0LA0LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_48 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RD1RA_---1RE_1LF0RC_1LG0LE_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LD1LA_---1LE_1RF0LC_1RG0RE_1LE1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_49 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_50 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_51 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF0RD_1RC1LE_1RF0LC_1RA1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF0LD_1LC1RE_1LF0RC_1LA1RA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_52 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0LF_1LE1RG_1LC0LC_0LG0LA_0RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC---_0LD0RF_1RE1LG_1RC0RC_0RG0RA_0LB1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_53 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_0LE0RF_1RF1LE_0RB0LA_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_0RE0LF_1LF1RE_0LB0RA_1RG0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_54 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RE_1LB0LB_0RF0RG_1LF0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LE_1RB0RB_0LF0LG_1RF0LC_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_55 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RE_1RC0LC_1RF0LG_1RD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB0LE_1LC0RC_1LF0RG_1LD1LG_0LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_56 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RE_1RC0LC_1RF1RC_1RD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB0LE_1LC0RC_1LF1LC_1LD1LG_0LD---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_57 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RG_1RF1LE_0RA0LB_0RB---_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LG_1LF1RE_0LA0RB_0LB---_1LF0LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_58 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LA_1RF1LE_1RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA1RA_1LF1RE_1LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_59 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LB_1RG1LE_0RE0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA1RB_1LG1RE_0LE0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_60 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LD_1RG1LE_0RE0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA1RD_1LG1RE_0LE0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_61 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RG_0LE1LE_1RF0LA_0RF1RA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LG_0RE1RE_1LF0RA_0LF1LA_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_62 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RG_0LE1LE_1RF0LA_0RF1RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LG_0RE1RE_1LF0RA_0LF1LA_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_63 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1LE_1RF0RC_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1RE_1LF0LC_0RD0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_64 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1LE_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1RE_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_65 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RA_1RE0LD_0RF0RE_1LC0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LA_1LE0RD_0LF0LE_1RC0LG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_66 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RA_1RE0LD_0RF0RE_1LC1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LA_1LE0RD_0LF0LE_1RC1LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_67 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RE_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LE_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_68 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RF_1LA0LE_0RB0RF_1RG---_1RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LF_1RA0RE_0LB0LF_1LG---_1LD0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_69 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD1LE_1RG1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RD1RE_1LG1RE_0RD0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_70 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD1RE_1RG1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RD1LE_1LG1RE_0RD0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_71 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA1LA_1RF1LE_1RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA1RA_1LF1RE_1LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_72 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA1LB_1RF1LE_0RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA1RB_1LF1RE_0LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_73 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA1LB_1RF1LE_1RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA1RB_1LF1RE_1LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_74 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1LA_1RF1LE_1RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1RA_1LF1RE_1LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_75 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1LB_1RF1LE_0LC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1RB_1LF1RE_0RC0RG_1LG---_0LA0LF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_76 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1LB_1RF1LE_0RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1RB_1LF1RE_0LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_77 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1LB_1RF1LE_1RC0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1RB_1LF1RE_1LC0RG_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_78 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1RF_0RC1LE_0LD0LF_0RA0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1LF_0LC1RE_0RD0RF_0LA0LG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_79 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1RF_0RC1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB1LF_0LC1RE_0RD0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_80 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1LA_1RG1LE_1RC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD1RA_1LG1RE_1LC0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_81 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1LB_1RG1LE_0RC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD1RB_1LG1RE_0LC0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_82 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1LB_1RG1LE_1RC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD1RB_1LG1RE_1LC0RF_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_83 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LE0LC_1RF1LB_0RA0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LF_1RE0RC_1LF1RB_0LA0LG_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_84 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LE0LC_1RF1LB_0RA0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LF_1RE0RC_1LF1RB_0LA0LG_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_85 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RE_1LG0RA_0LA1RF_0RB---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LE_1RG0LA_0RA1LF_0LB---_0RC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_86 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RE_1LG0RA_0LA1RF_0RB---_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LE_1RG0LA_0RA1LF_0LB---_0RC0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_87 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_1LE0RA_0LC1RF_0RB1LD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_1RE0LA_0RC1LF_0LB1RD_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_88 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RF_1LA0RC_1LB0LE_0RG---_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD0LF_1RA0LC_1RB0RE_0LG---_0RG1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_89 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RF_1LE0RB_0LA1RC_1LD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LF_1RE0LB_0RA1LC_1RD0LG_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_90 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RF_1LE0RB_0LA1RC_1LD0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LF_1RE0LB_0RA1LC_1RD0LG_1RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_91 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0LE_1RF0LC_1LB1LD_1RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0RE_1LF0RC_1RB1RD_1LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_92 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0LB_1LA0LE_1LB0LC_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD0RB_1RA0RE_1RB0RC_1LF0LG_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_93 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0RF_1LA0LE_1LD1LB_0RA1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD0LF_1RA0RE_1RD1RB_0LA1LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_94 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD0RC_1RE0RF_1LF---_1LB1LA_1RB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD0LC_1LE0LF_1RF---_1RB1RA_1LB1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_95 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RF_1LE1LB_1RG0LA_0RD---_0LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1LF_1RE1RB_1LG0RA_0LD---_0RE0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_018_96 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RF_1LE1LB_1RG0LA_1RA---_0LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1LF_1RE1RB_1LG0RA_1LA---_0RE0LE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_018_97 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RG_1RE0LF_1LF0RD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LG_1LE0RF_1RF0LD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_018_98 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LE_1LE0LD_1RF0LB_0RF1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RE_1RE0RD_1LF0RB_0LF1LG_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_018_99 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LF_0LC1RE_0RF---_0RD0LG_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RF_0RC1LE_0LF---_0LD0RG_1RC0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
