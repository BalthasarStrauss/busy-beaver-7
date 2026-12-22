(* FAR7_052.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 52/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 52%uint63); (62%uint63, 21%uint63); (2%uint63, 54%uint63); (62%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (53%uint63, 21%uint63); (2%uint63, 51%uint63); (55%uint63, 21%uint63); (2%uint63, 51%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 59%uint63); (9%uint63, 60%uint63); (12%uint63, 61%uint63); (13%uint63, 62%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 19%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (45%uint63, 60%uint63); (46%uint63, 60%uint63); (47%uint63, 60%uint63); (49%uint63, 60%uint63); (50%uint63, 60%uint63); (51%uint63, 60%uint63); (51%uint63, 60%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (20%uint63, 63%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 8%uint63); (34%uint63, 4%uint63); (36%uint63, 5%uint63); (23%uint63, 10%uint63); (25%uint63, 11%uint63); (50%uint63, 12%uint63); (52%uint63, 13%uint63); (6%uint63, 8%uint63); (54%uint63, 14%uint63); (7%uint63, 8%uint63); (9%uint63, 8%uint63); (43%uint63, 18%uint63); (45%uint63, 19%uint63); (47%uint63, 20%uint63); (54%uint63, 21%uint63); (54%uint63, 22%uint63); (54%uint63, 24%uint63); (15%uint63, 8%uint63); (16%uint63, 8%uint63); (17%uint63, 8%uint63); (47%uint63, 30%uint63); (47%uint63, 31%uint63); (36%uint63, 28%uint63); (47%uint63, 32%uint63); (36%uint63, 29%uint63); (54%uint63, 38%uint63); (54%uint63, 38%uint63); (51%uint63, 37%uint63); (53%uint63, 39%uint63); (26%uint63, 8%uint63); (27%uint63, 8%uint63); (27%uint63, 8%uint63); (54%uint63, 48%uint63); (34%uint63, 4%uint63); (54%uint63, 49%uint63); (34%uint63, 4%uint63); (33%uint63, 8%uint63); (47%uint63, 32%uint63); (35%uint63, 8%uint63); (55%uint63, 63%uint63); (54%uint63, 61%uint63); (57%uint63, 63%uint63); (36%uint63, 40%uint63); (54%uint63, 61%uint63); (36%uint63, 42%uint63); (58%uint63, 63%uint63); (36%uint63, 46%uint63); (47%uint63, 20%uint63); (47%uint63, 20%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (60%uint63, 63%uint63); (36%uint63, 29%uint63); (36%uint63, 29%uint63); (60%uint63, 63%uint63); (36%uint63, 29%uint63); (47%uint63, 32%uint63); (54%uint63, 49%uint63); (35%uint63, 8%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (55%uint63, 22%uint63); (57%uint63, 23%uint63); (58%uint63, 24%uint63); (59%uint63, 25%uint63); (61%uint63, 26%uint63); (62%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 44%uint63); (2%uint63, 31%uint63); (2%uint63, 44%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (35%uint63, 21%uint63); (19%uint63, 21%uint63); (37%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 60%uint63); (2%uint63, 60%uint63); (2%uint63, 60%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 43%uint63); (36%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (38%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (47%uint63, 22%uint63); (49%uint63, 23%uint63); (51%uint63, 24%uint63); (52%uint63, 25%uint63); (53%uint63, 26%uint63); (54%uint63, 27%uint63); (55%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (30%uint63, 21%uint63); (2%uint63, 63%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 50%uint63); (2%uint63, 39%uint63); (2%uint63, 50%uint63); (2%uint63, 40%uint63); (19%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 45%uint63); (2%uint63, 33%uint63); (2%uint63, 35%uint63); (46%uint63, 21%uint63); (2%uint63, 36%uint63); (48%uint63, 21%uint63); (2%uint63, 37%uint63); (48%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (13%uint63, 3%uint63); (21%uint63, 4%uint63); (37%uint63, 11%uint63); (30%uint63, 9%uint63); (31%uint63, 10%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (27%uint63, 16%uint63); (28%uint63, 17%uint63); (37%uint63, 15%uint63); (32%uint63, 14%uint63); (7%uint63, 12%uint63); (43%uint63, 19%uint63); (37%uint63, 20%uint63); (21%uint63, 25%uint63); (21%uint63, 26%uint63); (32%uint63, 22%uint63); (21%uint63, 38%uint63); (37%uint63, 29%uint63); (7%uint63, 18%uint63); (43%uint63, 35%uint63); (32%uint63, 33%uint63); (32%uint63, 34%uint63); (37%uint63, 44%uint63); (37%uint63, 45%uint63); (7%uint63, 23%uint63); (7%uint63, 24%uint63); (37%uint63, 53%uint63); (7%uint63, 54%uint63); (7%uint63, 55%uint63); (7%uint63, 56%uint63); (43%uint63, 57%uint63); (43%uint63, 58%uint63); (21%uint63, 38%uint63); (32%uint63, 63%uint63); (7%uint63, 36%uint63); (37%uint63, 45%uint63); (32%uint63, 41%uint63); (32%uint63, 42%uint63); (43%uint63, 35%uint63); (43%uint63, 35%uint63); (7%uint63, 46%uint63); (37%uint63, 51%uint63); (37%uint63, 52%uint63); (32%uint63, 34%uint63); (28%uint63, 17%uint63); (28%uint63, 17%uint63); (28%uint63, 17%uint63); (32%uint63, 59%uint63); (37%uint63, 20%uint63); (37%uint63, 20%uint63); (37%uint63, 53%uint63); (31%uint63, 47%uint63); (31%uint63, 48%uint63); (31%uint63, 49%uint63); (21%uint63, 38%uint63); (21%uint63, 38%uint63); (43%uint63, 35%uint63); (32%uint63, 63%uint63); (32%uint63, 63%uint63); (32%uint63, 59%uint63); (43%uint63, 35%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (14%uint63, 4%uint63); (3%uint63, 33%uint63); (15%uint63, 6%uint63); (5%uint63, 35%uint63); (63%uint63, 7%uint63); (17%uint63, 38%uint63); (23%uint63, 39%uint63); (27%uint63, 40%uint63); (31%uint63, 41%uint63); (56%uint63, 59%uint63); (57%uint63, 60%uint63); (58%uint63, 61%uint63); (58%uint63, 61%uint63); (62%uint63, 16%uint63); (62%uint63, 19%uint63); (18%uint63, 35%uint63); (63%uint63, 7%uint63); (63%uint63, 8%uint63); (20%uint63, 35%uint63); (63%uint63, 9%uint63); (24%uint63, 6%uint63); (25%uint63, 6%uint63); (63%uint63, 7%uint63); (62%uint63, 42%uint63); (62%uint63, 43%uint63); (32%uint63, 6%uint63); (63%uint63, 7%uint63); (34%uint63, 6%uint63); (36%uint63, 6%uint63); (37%uint63, 6%uint63); (63%uint63, 7%uint63); (62%uint63, 44%uint63); (21%uint63, 33%uint63); (62%uint63, 45%uint63); (22%uint63, 33%uint63); (62%uint63, 47%uint63); (62%uint63, 48%uint63); (26%uint63, 33%uint63); (28%uint63, 33%uint63); (29%uint63, 33%uint63); (30%uint63, 33%uint63); (46%uint63, 35%uint63); (49%uint63, 35%uint63); (50%uint63, 35%uint63); (51%uint63, 35%uint63); (63%uint63, 10%uint63); (52%uint63, 35%uint63); (52%uint63, 35%uint63); (63%uint63, 11%uint63); (63%uint63, 12%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (55%uint63, 6%uint63); (55%uint63, 6%uint63); (62%uint63, 48%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (53%uint63, 33%uint63); (54%uint63, 33%uint63); (54%uint63, 33%uint63); (62%uint63, 16%uint63); (62%uint63, 19%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (54%uint63, 4%uint63); (55%uint63, 5%uint63); (6%uint63, 46%uint63); (7%uint63, 47%uint63); (56%uint63, 8%uint63); (57%uint63, 9%uint63); (12%uint63, 48%uint63); (13%uint63, 49%uint63); (16%uint63, 50%uint63); (17%uint63, 51%uint63); (58%uint63, 10%uint63); (59%uint63, 11%uint63); (18%uint63, 52%uint63); (19%uint63, 53%uint63); (60%uint63, 14%uint63); (61%uint63, 15%uint63); (62%uint63, 20%uint63); (62%uint63, 20%uint63); (19%uint63, 53%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (55%uint63, 38%uint63); (55%uint63, 39%uint63); (55%uint63, 40%uint63); (55%uint63, 41%uint63); (55%uint63, 42%uint63); (55%uint63, 43%uint63); (55%uint63, 44%uint63); (55%uint63, 44%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (7%uint63, 47%uint63); (19%uint63, 53%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (59%uint63, 11%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_052_00 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RG_0RA0RE_1RD1LF_1RA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LG_0LA0LE_1LD1RF_1LA0RD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_01 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RG_0RA0RE_1RD1LF_0LE0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD1LG_0LA0LE_1LD1RF_0RE0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_02 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RG_0RA0RE_1RD1LF_1RA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD1LG_0LA0LE_1LD1RF_1LA0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_0LA---_1RG1LF_0LE0LG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_0RA---_1LG1RF_0RE0RG_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RG_0LA---_1RG1LF_0LE0LG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD1LG_0RA---_1LG1RF_0RE0RG_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RG_0LA---_1RG1LF_1RA0LG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD1LG_0RA---_1LG1RF_1LA0RG_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_06 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0RG_1LB0LA_1RB1LF_0LE0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD0LG_1RB0RA_1LB1RF_0RE0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_07 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0RG_1LB0LA_1RB1LF_0LE0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD0LG_1RB0RA_1LB1RF_0RE0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_08 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1RG_1LB0LA_1RB1LF_0LE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD1LG_1RB0RA_1LB1RF_0RE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_09 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LD0LC_1RF1LE_1LB1LD_1RG1RA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LF_0RD0RC_1LF1RE_1RB1RD_1LG1LA_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_10 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0LC_1LA1LE_1RA1LC_---0RG_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0RC_1RA1RE_1LA1RC_---0LG_0LE1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_11 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RA_0LF0LE_0LC0RE_0RA0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LA_0RF0RE_0RC0LE_0LA0LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_12 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RA_0LF0LE_0LC0RE_1RE0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LA_0RF0RE_0RC0LE_1LE0LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_13 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0RE_1RD1LF_0LE0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LF_0LA0LE_1LD1RF_0RE0RD_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_14 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1RD_0RA0RE_1RD1LF_0LE0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD1LD_0LA0LE_1LD1RF_0RE0RD_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_15 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0RE_0LC0LA_1RF0LC_---0RG_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0LE_0RC0RA_1LF0RC_---0LG_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_16 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD0LC_1LE0RE_1RF0RA_---1LB_0LB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC1RG_0LD0RC_1RE0LE_1LF0LA_---1RB_0RB1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_17 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RC_1LE0LC_1RF0RD_---0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LC_1RE0RC_1LF0LD_---0LG_1LE1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_18 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LF_0RE1RD_1RA0RC_1LG0RC_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RF_0LE1LD_1LA0LC_1RG0LC_0RC1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_19 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LE_1LB1RE_0LF0LB_1RD0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RE_1RB1LE_0RF0RB_1LD0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_20 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LE_1LE1RE_0LF0LB_1RD0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RE_1RE1LE_0RF0RB_1LD0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_21 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LG_1RF0RE_0RD---_1LB1RG_0LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RG_1LF0LE_0LD---_1RB1LG_0RD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_22 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LG_1RF0RE_0RD---_1LG1RG_0LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RG_1LF0LE_0LD---_1RG1LG_0RD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_23 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_---1RE_1RF1LB_0RB0RG_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA1RE_---1LE_1LF1RB_0LB0LG_1LE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_24 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_---1RE_1RF1LB_1RB0RG_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA1RE_---1LE_1LF1RB_1LB0LG_1LE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_25 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LA_1RE0LB_0RF1RE_1RC0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RA_1LE0RB_0LF1LE_1LC0LG_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_26 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LE_1LA0RB_1RD0RF_0RG0RB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RE_1RA0LB_1LD0LF_0LG0LB_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_27 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LB_1LA1RD_0RF0RD_---0RG_1LG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RB_1RA1LD_0LF0LD_---0LG_1RG1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_28 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LB_1LA1RD_1RF0RD_---1RG_1RC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RB_1RA1LD_1LF0LD_---1LG_1LC0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_29 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LB_1LA1LB_0RC1RF_---0RG_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RB_1RA1RB_0LC1LF_---0LG_1LD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_30 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RA_1LE0LD_1RC0RC_---1RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LA_1RE0RD_1LC0LC_---1LG_1LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_31 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RC_1LE0LD_1LA0LA_---1RG_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LC_1RE0RD_1RA0RA_---1LG_0RE1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_32 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LE_1LA0RE_1RD1LB_---1RG_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RE_1RA0LE_1LD1RB_---1LG_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_33 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LE_1LA0RE_1RD1LB_---1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RE_1RA0LE_1LD1RB_---1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_34 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LE_1LA0RE_1RD1LB_---1RG_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RE_1RA0LE_1LD1RB_---1LG_1LE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_35 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_0RG0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_0LG0LB_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_36 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_0RG1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_0LG1RC_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_37 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_0RG1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_0LG1RF_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_38 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_0RG1RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_0LG1LA_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_39 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_0RG1RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_0LG1LB_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_40 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1LE0RF_1LA1RE_1RG1RA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RA_1RE0LF_1RA1LE_1LG1LA_---1RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_41 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0RB_1LA0LC_1RC1RF_0RG0RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0LB_1RA0RC_1LC1LF_0LG0LE_---1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_42 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RB_1RD0LA_0RG1RC_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC---_1LF0RD_1RE0LB_1LD0RA_0LG1LC_0LE1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_43 : ~halts (TM_from_str "1RB1LC_0LC0RB_1RA1LD_1LB0LE_1LF1LE_1RG0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC0LB_1LA1RD_1RB0RE_1RF1RE_1LG0RA_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_44 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0RD_1RC1LB_1LA0LB_1RG1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0LD_1LC1RB_1RA0RB_1LG1LA_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_45 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LA0LD_1RE0RF_1LF---_1RC0LB_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC0LG_1RA0RD_1LE0LF_1RF---_1LC0RB_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_46 : ~halts (TM_from_str "1RB1LC_0LC1LA_1RF1RD_1LE0LD_0RC1LF_1LB0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC1RA_1LF1LD_1RE0RD_0LC1RF_1RB0LG_---1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_47 : ~halts (TM_from_str "1RB1LC_0LC1RC_1RF1LD_0LE0LD_1LB0RG_0RE1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC1LC_1LF1RD_0RE0RD_1RB0LG_0LE1LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_48 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LA0LD_1RE0LB_0RB0RG_0RD1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC1LF_1RA0RD_1LE0RB_0LB0LG_0LD1LF_---0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_052_49 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LA0LD_1RE0LB_0RB0RG_0RD1RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0RC1LF_1RA0RD_1LE0RB_0LB0LG_0LD1LF_---1LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_50 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA0LD_0RF1RB_0RG1RC_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA0RD_0LF1LB_0LG1LC_1LD0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_51 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RA_0RE1RG_1LG1RF_0RE0LF_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LA_0LE1LG_1RG1LF_0LE0RF_0RA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_52 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE1RF_1LF1RD_0LA0LF_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE1LF_1RF1LD_0RA0RF_1LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_53 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RA_0RE0LF_1LF1RC_0LA0LG_0LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LA_0LE0RF_1RF1LC_0RA0RG_0RE0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_54 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RE_1LE0LF_1RC0LD_0LG0RA_0RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LE_1RE0RF_1LC0RD_0RG0LA_0LB0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_55 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RC_0RE0LG_1RF0LA_1LD1RB_1LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC---_1LD1LC_0LE0RG_1LF0RA_1RD1LB_1RA1RE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_56 : ~halts (TM_from_str "1RB1LC_0RC0LF_0LD0RD_1RE0LB_1RF---_1LG0RA_0LB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0RF_0RD0LD_1LE0RB_1LF---_1RG0LA_0RB1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_57 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD0RF_1LE1LD_0LA0LD_1RG1RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD0LF_1RE1RD_0RA0RD_1LG1LB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_58 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1LG_1LA0RE_---1RF_1RD0LG_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD1RG_1RA0LE_---1LF_1LD0RG_1RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_59 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0RG_0RE0RD_1LF0LA_1LG---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0LG_0LE0LD_1RF0RA_1RG---_1LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_60 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0RG_1LE0LC_1RF0RA_---0RC_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0LG_1RE0RC_1LF0LA_---0LC_0LE1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_61 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RC_1LA0RF_1RC1RB_---1RG_1RD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LC_1RA0LF_1LC1LB_---1LG_1LD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_62 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_1LA0RG_1RD1RE_---0LG_0LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_1RA0LG_1LD1LE_---0RG_0RG1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_63 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1RF_1LA0RG_1RD1RE_---0LD_0LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1LF_1RA0LG_1LD1LE_---0RD_0RG1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_64 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RG_1RC1LE_1LD1LA_1RA0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LG_1LC1RE_1RD1RA_1LA0RE_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_65 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LA_1RE0LA_1RC1RD_---0RG_0RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RA_1LE0RA_1LC1LD_---0LG_0LB0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_66 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LA_1RE0LA_1RC1RD_---1RG_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RA_1LE0RA_1LC1LD_---1LG_1LB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_67 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LA_1RE0LA_1RC1RD_---1RG_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RA_1LE0RA_1LC1LD_---1LG_1LB1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_68 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LD_1LE1LB_1RF1RA_0LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0RD_1RE1RB_1LF1LA_0RE1LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_69 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1RF_1LE1LB_1RA0LD_0LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD1LF_1RE1RB_1LA0RD_0RE1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_70 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD1RC_1LE0LE_0LF0RF_1RA1LD_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD1LC_1RE0RE_0RF0LF_1LA1RD_---1RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_71 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD0RF_1LE1LD_0LA0LD_1RG1RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1RB_1LD0LF_1RE1RD_0RA0RD_1LG1LB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_72 : ~halts (TM_from_str "1RB1LC_0RC1LC_1RD0RF_1LE1LD_0LA0LD_1RG1RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1RC_1LD0LF_1RE1RD_0RA0RD_1LG1LB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_73 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RB_1LE1LF_1LA0LD_1RG0RC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LB_1RE1RF_1RA0RD_1LG0LC_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_74 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RE_0LA0LD_0LG1RF_1RE0LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LE_0RA0RD_0RG1LF_1LE0RA_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_75 : ~halts (TM_from_str "1RB1LC_0RC1RA_1RD0LD_0LE0LF_1LC1RE_1RG0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LA_1LD0RD_0RE0RF_1RC1LE_1LG0LF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_76 : ~halts (TM_from_str "1RB1LC_0RC1RA_1RD0LD_0LE0LF_1RG1RF_1LC0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LA_1LD0RD_0RE0RF_1LG1LF_1RC0LE_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_77 : ~halts (TM_from_str "1RB1LC_0RC1RA_1RD0RF_1LE1LB_1RF0LD_0LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LA_1LD0LF_1RE1RB_1LF0RD_0RE1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_052_78 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1RE_1LA1LF_---0LD_1LA0RG_1LA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1LE_1RA1RF_---0RD_1RA0LG_1RA1LF") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_79 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RF_1LE1LD_0LA0LD_1RG1RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LF_1RE1RD_0RA0RD_1LG1LB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_80 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0RE_0LA0LD_1LG0RF_1LA0RA_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0LE_0RA0RD_1RG0LF_1RA0LA_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_81 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RF_1RE1RB_0LC---_1RG0LE_1RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LF_1LE1LB_0RC---_1LG0RE_1LC0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_82 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA0LD_1LF1RA_0LG1RC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA0RD_1RF1LA_0RG1LC_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_83 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0RA_0LA0LD_0RG0RD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0LA_0RA0RD_0LG0LD_---1RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_84 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0RA_0LA0LD_1RG0RD_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0LA_0RA0RD_1LG0LD_---1RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_85 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_1LA0LB_1LF1RB_---0RE_0RF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_1RA0RB_1RF1LB_---0LE_0LF0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_86 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD0RE_1LE0RA_1LF1RC_1LA1RG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LF_0RD0LE_1RE0LA_1RF1LC_1RA1LG_---0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_87 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RG_1LE0LC_0LA0RB_---0RD_0LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LG_1RE0RC_0RA0LB_---0LD_0RC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_88 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LF_0RE1RD_1RA0RC_1LG0RC_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RF_0LE1LD_1LA0LC_1RG0LC_0RC1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_89 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RG_1LB0RE_1RF1RC_---0RD_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LG_1RB0LE_1LF1LC_---0LD_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_90 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD1LF_1RD0RE_---1RF_1LG0RB_0LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0RG_1LD1RF_1LD0LE_---1LF_1RG0LB_0RC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_91 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_0RC1RE_---1RB_0LG1LB_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_0LC1LE_---1LB_0RG1RB_0RB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_92 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1LE1RE_---1RB_0LG1LB_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1RE1LE_---1LB_0RG1RB_0RB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_052_93 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1LE1RE_---1RB_0LG1LB_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1RE1LE_---1LB_0RG1RB_0RB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_94 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_0RE0LG_1LE0LF_0RA0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_0LE0RG_1RE0RF_0LA0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_052_95 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_0RE0LG_1LE0LF_0RA1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_0LE0RG_1RE0RF_0LA1RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_96 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_1RE0LB_---1RF_1RE1RG_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_1LE0RB_---1LF_1LE1LG_0RG1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_97 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_1RE0LB_---1RF_1RE1RG_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_1LE0RB_---1LF_1LE1LG_1LB1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_98 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_1RE0LF_---1RD_1RG1RF_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_1LE0RF_---1LD_1LG1LF_0RG1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_052_99 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_1RE0LF_---1RD_1RG1RF_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_1LE0RF_---1LD_1LG1LF_1LB1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
