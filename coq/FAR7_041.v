(* FAR7_041.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 41/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (4%uint63, 5%uint63); (14%uint63, 9%uint63); (10%uint63, 11%uint63); (31%uint63, 6%uint63); (28%uint63, 13%uint63); (8%uint63, 19%uint63); (18%uint63, 20%uint63); (55%uint63, 45%uint63); (24%uint63, 21%uint63); (31%uint63, 12%uint63); (43%uint63, 17%uint63); (55%uint63, 60%uint63); (16%uint63, 32%uint63); (56%uint63, 23%uint63); (37%uint63, 44%uint63); (55%uint63, 60%uint63); (30%uint63, 21%uint63); (42%uint63, 29%uint63); (31%uint63, 35%uint63); (31%uint63, 15%uint63); (56%uint63, 33%uint63); (55%uint63, 60%uint63); (24%uint63, 36%uint63); (56%uint63, 34%uint63); (63%uint63, 48%uint63); (49%uint63, 47%uint63); (26%uint63, 32%uint63); (28%uint63, 13%uint63); (24%uint63, 39%uint63); (27%uint63, 19%uint63); (59%uint63, 38%uint63); (55%uint63, 60%uint63); (55%uint63, 60%uint63); (43%uint63, 17%uint63); (31%uint63, 22%uint63); (58%uint63, 21%uint63); (28%uint63, 13%uint63); (31%uint63, 25%uint63); (63%uint63, 48%uint63); (49%uint63, 47%uint63); (41%uint63, 19%uint63); (40%uint63, 32%uint63); (31%uint63, 61%uint63); (55%uint63, 45%uint63); (56%uint63, 34%uint63); (31%uint63, 35%uint63); (31%uint63, 61%uint63); (62%uint63, 21%uint63); (59%uint63, 38%uint63); (59%uint63, 38%uint63); (63%uint63, 48%uint63); (59%uint63, 38%uint63); (56%uint63, 34%uint63); (16%uint63, 50%uint63); (52%uint63, 32%uint63); (49%uint63, 47%uint63); (24%uint63, 39%uint63); (57%uint63, 19%uint63); (55%uint63, 45%uint63); (43%uint63, 17%uint63); (24%uint63, 39%uint63); (58%uint63, 21%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (11%uint63, 5%uint63); (4%uint63, 8%uint63); (12%uint63, 17%uint63); (4%uint63, 9%uint63); (4%uint63, 10%uint63); (6%uint63, 15%uint63); (6%uint63, 16%uint63); (6%uint63, 19%uint63); (4%uint63, 22%uint63); (4%uint63, 26%uint63); (20%uint63, 44%uint63); (21%uint63, 45%uint63); (34%uint63, 38%uint63); (35%uint63, 39%uint63); (12%uint63, 60%uint63); (28%uint63, 48%uint63); (46%uint63, 43%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (6%uint63, 27%uint63); (29%uint63, 54%uint63); (30%uint63, 57%uint63); (30%uint63, 57%uint63); (6%uint63, 31%uint63); (47%uint63, 49%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (4%uint63, 41%uint63); (53%uint63, 50%uint63); (6%uint63, 36%uint63); (6%uint63, 37%uint63); (4%uint63, 51%uint63); (4%uint63, 52%uint63); (55%uint63, 58%uint63); (56%uint63, 59%uint63); (11%uint63, 13%uint63); (11%uint63, 14%uint63); (6%uint63, 42%uint63); (6%uint63, 42%uint63); (56%uint63, 59%uint63); (11%uint63, 18%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (4%uint63, 61%uint63); (4%uint63, 62%uint63); (12%uint63, 63%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (6%uint63, 19%uint63); (6%uint63, 19%uint63); (4%uint63, 62%uint63); (12%uint63, 63%uint63); (4%uint63, 62%uint63); (4%uint63, 62%uint63); (12%uint63, 63%uint63); (11%uint63, 25%uint63); (11%uint63, 25%uint63); (12%uint63, 60%uint63); (6%uint63, 19%uint63); (6%uint63, 19%uint63); (12%uint63, 60%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (22%uint63, 31%uint63); (46%uint63, 5%uint63); (46%uint63, 7%uint63); (30%uint63, 6%uint63); (23%uint63, 32%uint63); (34%uint63, 8%uint63); (24%uint63, 33%uint63); (35%uint63, 10%uint63); (25%uint63, 38%uint63); (36%uint63, 12%uint63); (26%uint63, 39%uint63); (37%uint63, 14%uint63); (27%uint63, 40%uint63); (28%uint63, 44%uint63); (29%uint63, 45%uint63); (29%uint63, 45%uint63); (41%uint63, 15%uint63); (42%uint63, 16%uint63); (43%uint63, 17%uint63); (43%uint63, 17%uint63); (46%uint63, 9%uint63); (46%uint63, 11%uint63); (46%uint63, 13%uint63); (46%uint63, 18%uint63); (46%uint63, 19%uint63); (46%uint63, 20%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 55%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (46%uint63, 55%uint63); (46%uint63, 55%uint63); (46%uint63, 55%uint63); (46%uint63, 55%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (46%uint63, 55%uint63); (46%uint63, 55%uint63); (46%uint63, 55%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (47%uint63, 5%uint63); (48%uint63, 5%uint63); (49%uint63, 5%uint63); (50%uint63, 5%uint63); (51%uint63, 5%uint63); (52%uint63, 5%uint63); (53%uint63, 5%uint63); (54%uint63, 5%uint63); (54%uint63, 5%uint63); (34%uint63, 8%uint63); (34%uint63, 8%uint63); (34%uint63, 8%uint63); (37%uint63, 14%uint63); (34%uint63, 8%uint63); (37%uint63, 14%uint63); (34%uint63, 8%uint63); (37%uint63, 14%uint63); (34%uint63, 8%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 6%uint63); (4%uint63, 12%uint63); (5%uint63, 21%uint63); (7%uint63, 23%uint63); (16%uint63, 11%uint63); (8%uint63, 25%uint63); (9%uint63, 27%uint63); (18%uint63, 14%uint63); (10%uint63, 50%uint63); (15%uint63, 63%uint63); (13%uint63, 55%uint63); (17%uint63, 25%uint63); (22%uint63, 14%uint63); (19%uint63, 55%uint63); (20%uint63, 63%uint63); (30%uint63, 58%uint63); (18%uint63, 24%uint63); (31%uint63, 59%uint63); (26%uint63, 14%uint63); (29%uint63, 63%uint63); (42%uint63, 21%uint63); (32%uint63, 59%uint63); (28%uint63, 25%uint63); (33%uint63, 55%uint63); (45%uint63, 21%uint63); (39%uint63, 59%uint63); (34%uint63, 25%uint63); (18%uint63, 38%uint63); (43%uint63, 63%uint63); (35%uint63, 23%uint63); (36%uint63, 23%uint63); (37%uint63, 23%uint63); (44%uint63, 14%uint63); (18%uint63, 41%uint63); (47%uint63, 27%uint63); (48%uint63, 27%uint63); (49%uint63, 27%uint63); (46%uint63, 55%uint63); (40%uint63, 23%uint63); (53%uint63, 27%uint63); (52%uint63, 55%uint63); (16%uint63, 11%uint63); (43%uint63, 63%uint63); (51%uint63, 59%uint63); (16%uint63, 11%uint63); (56%uint63, 14%uint63); (60%uint63, 50%uint63); (61%uint63, 50%uint63); (62%uint63, 50%uint63); (57%uint63, 25%uint63); (54%uint63, 23%uint63); (56%uint63, 14%uint63); (62%uint63, 50%uint63); (53%uint63, 27%uint63); (45%uint63, 21%uint63); (51%uint63, 59%uint63); (18%uint63, 41%uint63); (17%uint63, 25%uint63); (17%uint63, 25%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (57%uint63, 25%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (56%uint63, 5%uint63); (57%uint63, 6%uint63); (25%uint63, 8%uint63); (7%uint63, 62%uint63); (9%uint63, 63%uint63); (58%uint63, 16%uint63); (32%uint63, 10%uint63); (59%uint63, 18%uint63); (35%uint63, 11%uint63); (40%uint63, 12%uint63); (47%uint63, 13%uint63); (48%uint63, 14%uint63); (52%uint63, 15%uint63); (53%uint63, 17%uint63); (19%uint63, 63%uint63); (53%uint63, 17%uint63); (20%uint63, 63%uint63); (59%uint63, 41%uint63); (59%uint63, 44%uint63); (59%uint63, 51%uint63); (59%uint63, 29%uint63); (59%uint63, 54%uint63); (59%uint63, 34%uint63); (57%uint63, 28%uint63); (59%uint63, 37%uint63); (59%uint63, 55%uint63); (22%uint63, 63%uint63); (21%uint63, 63%uint63); (59%uint63, 43%uint63); (59%uint63, 55%uint63); (57%uint63, 33%uint63); (24%uint63, 63%uint63); (23%uint63, 63%uint63); (57%uint63, 38%uint63); (59%uint63, 49%uint63); (27%uint63, 63%uint63); (26%uint63, 63%uint63); (59%uint63, 49%uint63); (57%uint63, 42%uint63); (60%uint63, 63%uint63); (30%uint63, 63%uint63); (31%uint63, 63%uint63); (61%uint63, 63%uint63); (36%uint63, 63%uint63); (39%uint63, 63%uint63); (57%uint63, 45%uint63); (57%uint63, 46%uint63); (31%uint63, 63%uint63); (39%uint63, 63%uint63); (61%uint63, 63%uint63); (57%uint63, 50%uint63); (57%uint63, 50%uint63); (61%uint63, 63%uint63); (61%uint63, 63%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (59%uint63, 44%uint63); (59%uint63, 44%uint63); (25%uint63, 8%uint63); (25%uint63, 8%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (56%uint63, 5%uint63); (57%uint63, 7%uint63); (27%uint63, 8%uint63); (6%uint63, 62%uint63); (58%uint63, 16%uint63); (9%uint63, 62%uint63); (33%uint63, 10%uint63); (59%uint63, 18%uint63); (40%uint63, 11%uint63); (43%uint63, 12%uint63); (47%uint63, 13%uint63); (49%uint63, 14%uint63); (51%uint63, 15%uint63); (53%uint63, 17%uint63); (19%uint63, 62%uint63); (53%uint63, 17%uint63); (20%uint63, 62%uint63); (59%uint63, 39%uint63); (59%uint63, 44%uint63); (59%uint63, 52%uint63); (63%uint63, 31%uint63); (59%uint63, 54%uint63); (59%uint63, 55%uint63); (63%uint63, 35%uint63); (63%uint63, 38%uint63); (57%uint63, 28%uint63); (22%uint63, 62%uint63); (59%uint63, 55%uint63); (63%uint63, 41%uint63); (21%uint63, 62%uint63); (25%uint63, 62%uint63); (57%uint63, 32%uint63); (63%uint63, 45%uint63); (23%uint63, 62%uint63); (26%uint63, 62%uint63); (63%uint63, 45%uint63); (24%uint63, 62%uint63); (60%uint63, 62%uint63); (57%uint63, 36%uint63); (29%uint63, 62%uint63); (30%uint63, 62%uint63); (57%uint63, 42%uint63); (61%uint63, 62%uint63); (29%uint63, 62%uint63); (34%uint63, 62%uint63); (57%uint63, 46%uint63); (37%uint63, 62%uint63); (57%uint63, 48%uint63); (37%uint63, 62%uint63); (57%uint63, 50%uint63); (61%uint63, 62%uint63); (57%uint63, 50%uint63); (61%uint63, 62%uint63); (61%uint63, 62%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (56%uint63, 5%uint63); (59%uint63, 44%uint63); (59%uint63, 44%uint63); (27%uint63, 8%uint63); (56%uint63, 5%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 7%uint63); (3%uint63, 8%uint63); (3%uint63, 9%uint63); (10%uint63, 14%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (3%uint63, 18%uint63); (16%uint63, 21%uint63); (17%uint63, 22%uint63); (19%uint63, 24%uint63); (15%uint63, 20%uint63); (3%uint63, 26%uint63); (3%uint63, 28%uint63); (3%uint63, 29%uint63); (4%uint63, 23%uint63); (3%uint63, 30%uint63); (27%uint63, 32%uint63); (37%uint63, 48%uint63); (38%uint63, 49%uint63); (25%uint63, 24%uint63); (39%uint63, 53%uint63); (3%uint63, 43%uint63); (4%uint63, 31%uint63); (3%uint63, 44%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 36%uint63); (35%uint63, 24%uint63); (46%uint63, 54%uint63); (19%uint63, 40%uint63); (19%uint63, 41%uint63); (3%uint63, 52%uint63); (19%uint63, 42%uint63); (3%uint63, 18%uint63); (3%uint63, 18%uint63); (3%uint63, 18%uint63); (62%uint63, 53%uint63); (63%uint63, 53%uint63); (63%uint63, 53%uint63); (4%uint63, 45%uint63); (4%uint63, 50%uint63); (19%uint63, 47%uint63); (3%uint63, 58%uint63); (63%uint63, 53%uint63); (56%uint63, 20%uint63); (57%uint63, 20%uint63); (51%uint63, 24%uint63); (3%uint63, 52%uint63); (4%uint63, 55%uint63); (59%uint63, 20%uint63); (60%uint63, 54%uint63); (19%uint63, 47%uint63); (3%uint63, 26%uint63); (3%uint63, 26%uint63); (4%uint63, 50%uint63); (3%uint63, 26%uint63); (3%uint63, 58%uint63); (59%uint63, 20%uint63); (3%uint63, 18%uint63); (3%uint63, 18%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (6%uint63, 5%uint63); (21%uint63, 7%uint63); (2%uint63, 3%uint63); (22%uint63, 9%uint63); (4%uint63, 3%uint63); (20%uint63, 23%uint63); (8%uint63, 3%uint63); (47%uint63, 11%uint63); (10%uint63, 3%uint63); (59%uint63, 12%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (59%uint63, 15%uint63); (59%uint63, 16%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (59%uint63, 24%uint63); (59%uint63, 25%uint63); (27%uint63, 33%uint63); (44%uint63, 31%uint63); (28%uint63, 41%uint63); (29%uint63, 43%uint63); (19%uint63, 3%uint63); (26%uint63, 3%uint63); (26%uint63, 3%uint63); (59%uint63, 25%uint63); (42%uint63, 48%uint63); (54%uint63, 37%uint63); (55%uint63, 38%uint63); (32%uint63, 33%uint63); (30%uint63, 3%uint63); (42%uint63, 49%uint63); (34%uint63, 3%uint63); (59%uint63, 53%uint63); (27%uint63, 51%uint63); (27%uint63, 52%uint63); (39%uint63, 3%uint63); (40%uint63, 3%uint63); (61%uint63, 33%uint63); (63%uint63, 33%uint63); (35%uint63, 3%uint63); (55%uint63, 62%uint63); (36%uint63, 3%uint63); (44%uint63, 31%uint63); (27%uint63, 52%uint63); (27%uint63, 52%uint63); (56%uint63, 43%uint63); (45%uint63, 3%uint63); (46%uint63, 3%uint63); (59%uint63, 16%uint63); (57%uint63, 3%uint63); (58%uint63, 3%uint63); (50%uint63, 3%uint63); (44%uint63, 31%uint63); (44%uint63, 31%uint63); (55%uint63, 38%uint63); (59%uint63, 53%uint63); (59%uint63, 53%uint63); (60%uint63, 43%uint63); (55%uint63, 38%uint63); (42%uint63, 49%uint63); (40%uint63, 3%uint63); (42%uint63, 49%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_041_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LD_1LC1LA_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RD_1RC1RA_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LD_1LE1LA_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RD_1RE1RA_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LE_0LC---_0LF1LE_1LA0LB_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RE_0RC---_0RF1RE_1RA0RB_0LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RB_1LA0LF_1LF0LE_0RB0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD1LB_1RA0RF_1RF0RE_0LB0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_04 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD1RB_1RE0LF_1LD1RG_1LD1LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD1LB_1LE0RF_1RD1LG_1RD1RC_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_05 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD1RB_1RE0LF_1LF1RG_1LD1LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD1LB_1LE0RF_1RF1LG_1RD1RC_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_06 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD0RF_0LE1LB_0RA0LF_1RG0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1RD_0RD0LF_0RE1RB_0LA0RF_1LG0RC_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_07 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD1RG_0LB0LD_0RA1LF_1LB1LD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD1LG_0RB0RD_0LA1RF_1RB1RD_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_08 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD1RA_1LE---_1LA0LF_1LB1RD_0LE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD1LA_1RE---_1RA0RF_1RB1LD_0RE0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_09 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0LE_1LA1LE_0LC0RF_0RB1RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0RE_1RA1RE_0RC0LF_0LB1LG_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_10 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0LF_1LA1RE_0LC1RC_1LC0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0RF_1RA1LE_0RC1LC_1RC0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_11 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0LF_1LA1RE_0LC1RE_1LC0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0RF_1RA1LE_0RC1LE_1RC0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_12 : ~halts (TM_from_str "1RB0RE_1RC1RA_0RD1RA_1LE1RG_0LF0RB_0LA1LD_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_0LD1LA_1RE1LG_0RF0LB_0RA1RD_---1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_13 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LC0LD_1LG1LA_0RG1RF_1RG---_0RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_1RC0RD_1RG1RA_0LG1LF_1LG---_0LB0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_14 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0LG_---0LE_1RA1LF_1RG0LA_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0RG_---0RE_1LA1RF_1LG0RA_0RC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_15 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD1RF_1RA0LE_1LC0RD_---1RG_0LG0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD1LF_1LA0RE_1RC0LD_---1LG_0RG0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_16 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RF1LE_1LG0LD_1RA1RG_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LE_0RD---_1LF1RE_1RG0RD_1LA1LG_1RD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_17 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD---_1RF1LE_1LG0LD_1RA1RG_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD---_1LF1RE_1RG0RD_1LA1LG_1RD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_18 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RG_1LE1LA_0LF0LD_1RA0RA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1LG_1RE1RA_0RF0RD_1LA0LA_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_19 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RB_1LE0LD_1RF0LC_---0RA_0LF1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0LB_1RE0RD_1LF0RC_---0LA_0RF1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_20 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LD_1LC1LA_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0RD_1RC1RA_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_21 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LD_1LE1LA_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0RD_1RE1RA_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_22 : ~halts (TM_from_str "1RB0RF_0LB0RC_1RD0LE_1RE0RC_1LC0LF_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RB0LC_1LD0RE_1LE0LC_1RC0RF_1RE0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_23 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LD1RC_1LE1LB_1RA1LA_1RG1RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RD_1RD1LC_1RE1RB_1LA1RA_1LG1LE_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_24 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LE1LD_1LB0RE_1RD0LF_1LA0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RD_1RE1RD_1RB0LE_1LD0RF_1RA0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_25 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RA0LD_1LB1LD_0RD0RC_1RG0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RE_1LA0RD_1RB1RD_0LD0LC_1LG0LE_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_26 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RF0LD_1LE1LB_1LB0RA_0RE0LG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RE_1LF0RD_1RE1RB_1RB0LA_0LE0RG_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_27 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RF0LD_1LE1LB_1LB0RA_0RE0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RE_1LF0RD_1RE1RB_1RB0LA_0LE0LG_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_28 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RF0LD_1LE1LB_1LB0RA_0RE1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0RE_1LF0RD_1RE1RB_1RB0LA_0LE1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_29 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LA1LD_1LE0RG_0LC0LF_0RD0RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RA1RD_1RE0LG_0RC0RF_0LD0LA_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_30 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LA1LD_1LE0RG_0LC0LF_0RD0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RA1RD_1RE0LG_0RC0RF_0LD0LA_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_31 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1LD_1LA1LE_1LC0LA_1LF1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LA1RD_1RA1RE_1RC0RA_1RF1LG_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_32 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RA0RD_1LE0RG_1LF0LE_1RA0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LC_0LA0LD_1RE0LG_1RF0RE_1LA0RD_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_33 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RA0RD_1LE0RG_1LF0LE_1RA0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LC_0LA0LD_1RE0LG_1RF0RE_1LA0RD_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_34 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RD0LB_0RE---_1LF1RA_1LG0RA_1LB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LD0RB_0LE---_1RF1LA_1RG0LA_1RB1RG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_35 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LB_0LE0RA_1RA0LG_1RG---_0LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1RB_0RE0LA_1LA0RG_1LG---_0RD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_36 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1RC_1RA1LE_0LB0RG_1RE0LD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1LC_1LA1RE_0RB0LG_1LE0RD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_37 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RE0RD_1RC0LE_1LD0LF_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LD_1LE0LD_1LC0RE_1RD0RF_1RE0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_38 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0LD_1LC0RA_1RA1RF_1RD0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA0RD_1RC0LA_1LA1LF_1LD0RG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_39 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0LD_1LC0RA_1RA1RF_1RD0LG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA0RD_1RC0LA_1LA1LF_1LD0RG_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_40 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LB_1LA1LC_1LD0RA_0RG1RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD1RB_1RA1RC_1RD0LA_0LG1LD_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_41 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LB_1LA1LC_1LD0RA_1RG1RD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD1RB_1RA1RC_1RD0LA_1LG1LD_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_42 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LD1LC_1LE1LB_1RF1RE_1LG1RA_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LF_1RD1RC_1RE1RB_1LF1LE_1RG1LA_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_43 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LD1LC_1LE1LB_1RF1RE_1LG1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LF_1RD1RC_1RE1RB_1LF1LE_1RG1LA_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_44 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1LC_1LE0RF_1RA0LB_1RE---_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LG_0RD1RC_1RE0LF_1LA0RB_1LE---_0LE1LG") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_45 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD0RD_1LE1LA_1RF0LD_---1RC_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LD0LD_1RE1RA_1LF0RD_---1LC_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_46 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_1LC0LD_1RA1LA_0RG1RE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1RB_1RE1RD_1RC0RD_1LA1RA_0LG1LE_---0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_47 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RD1LD_1RE0LA_0RG1RA_1RA1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1RB_1LD1RD_1LE0RA_0LG1LA_1LA1LE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_48 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD0LC_1RE0LE_1LC0RA_0RD---_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD0RC_1LE0RE_1RC0LA_0LD---_1LD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_49 : ~halts (TM_from_str "1RB0RF_0LC1RA_0RA1LD_0LC1LE_0LA0LD_0RG---_1LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LA_0LA1RD_0RC1RE_0RA0RD_0LG---_1RE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_50 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA0LD_0RB0RE_1RD---_1RG0LG_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA0RD_0LB0LE_1LD---_1LG0RG_1RC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_51 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA0LD_0RB0RE_1RD0RG_1RE0LG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA0RD_0LB0LE_1LD0LG_1LE0RG_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_52 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RA0LD_0LE1LB_1LC0RA_0RG---_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LA_1LA0RD_0RE1RB_1RC0LA_0LG---_1LE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_53 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RE0RD_1RC0LE_1LD0LF_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LB_1LE0LD_1LC0RE_1RD0RF_1RE0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_54 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LF0RD_0RE1RG_1LA0LC_1RA0LE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LC_1RF0LD_0LE1LG_1RA0RC_1LA0RE_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_55 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LF0RD_0RE1RG_1LA0LC_1RA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LC_1RF0LD_0LE1LG_1RA0RC_1LA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_56 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LF0RD_0RE1RG_1LA0LC_1RA0LE_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LC_1RF0LD_0LE1LG_1RA0RC_1LA0RE_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_57 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RB0RD_1RE---_1LF0LF_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1LC_1LB0LD_1LE---_1RF0RF_1LA1RG_0RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_58 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RG_1LE1RD_1LF0LG_1RA0LE_0LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC---_0LD1LG_1RE1LD_1RF0RG_1LA0RE_0RD0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_59 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_60 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD1RG_1LE0RA_1LC1LD_0LF1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD1LG_1RE0LA_1RC1RD_0RF1RC_---0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_61 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0LA_1RE1LC_1LF0LB_1RG1LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0RA_1LE1RC_1RF0RB_1LG1RF_---0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_62 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LD_---0RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_63 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LF_---0RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_64 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0LE_1RE0RA_1LC0LF_1LB0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0RE_1LE0LA_1RC0RF_1RB0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_65 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LA_1LE0LE_1RA1LD_---0RB_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0RA_1RE0RE_1LA1RD_---0LB_0RA1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_66 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LA_1LE0LE_1RA1LD_---0RB_1LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0RA_1RE0RE_1LA1RD_---0LB_1RB1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_67 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0RE_1RE1LB_0LA0RA_1LC---_0LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0LE_1LE1RB_0RA0LA_1RC---_0RE1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_68 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0LB_1RA0LC_0RG0LA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LC_1RE0RB_1LA0RC_0LG0RA_---1LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_69 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RC_1LE0LB_1RA0LC_1RG0LA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LC_1RE0RB_1LA0RC_1LG0RA_---0RB") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_70 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LA0LE_0LE1LA_---1RG_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RC0RD_1RA0RE_0RE1RA_---1LG_0LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_71 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LA0RE_0LE1LA_---1RG_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RC0RD_1RA0LE_0RE1RA_---1LG_0LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_72 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LA1LE_1RC0RC_---1RG_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RC0RD_1RA1RE_1LC0LC_---1LG_0LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_73 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1RE0LE_0LE1LA_---1RG_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RC0RD_1LE0RE_0RE1RA_---1LG_0LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_74 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1RE0RE_0LE1LA_---1RG_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RC0RD_1LE0LE_0RE1RA_---1LG_0LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_75 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD0LC_0LE0RA_1RF1LC_1RD1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD0RC_0RE0LA_1LF1RC_1LD1LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_76 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD---_1LE0RE_0LG0LF_1LD0LE_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LD_1LD---_1RE0LE_0RG0RF_1RD0RE_1LG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_77 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_1LE0LB_1RA0LD_0RG1RE_1LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_1RE0RB_1LA0RD_0LG1LE_1RC0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_78 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LG_1LE0LB_1RA0LD_1RC1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RG_1RE0RB_1LA0RD_1LC1LE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_79 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RA_1LE0LB_1RB1RF_1RE0LG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LA_1RE0RB_1LB1LF_1LE0RG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_80 : ~halts (TM_from_str "1RB0RF_0RC0RE_1RD0LE_1LB0RC_1RA0LF_1LG---_1LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LE_1LD0RE_1RB0LC_1LA0RF_1RG---_1RB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_81 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD1RG_1LE0RA_1LC1LD_0LF1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LF_1LD1LG_1RE0LA_1RC1RD_0RF1RC_---0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_82 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD---_1LE1LA_1RF1LD_1RG1RA_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD---_1RE1RA_1LF1RD_1LG1LA_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_83 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LB_1LE1LG_1RA1LD_---1RE_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RB_1RE1RG_1LA1RD_---1LE_1LA0RC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_84 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LG_0LE0LA_1RF1LD_1RA0RC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RG_0RE0RA_1LF1RD_1LA0LC_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_041_85 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0RA_0LE---_0LF0LB_1LG0RD_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0LA_0RE---_0RF0RB_1RG0LD_1LB0LC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_86 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_1LE0RC_0LF0LD_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RE_1RE0LC_0RF0RD_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_87 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0RD_1LE1LA_1RF0LD_---1RC_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0LD_1RE1RA_1LF0RD_---1LC_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_88 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD0LC_0LE0RG_1LG1RF_0LB---_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD0RC_0RE0LG_1RG1LF_0RB---_1LD1LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_041_89 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1LE_1RA0LE_1RD1LC_1RG0RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA1RE_1LA0RE_1LD1RC_1LG0LF_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_90 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0RA_0LB---_1LF1LG_1RA0LE_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0LA_0RB---_1RF1RG_1LA0RE_0RC0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_91 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD1RG_1LE0RA_1LC1LD_0LF1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD1LG_1RE0LA_1RC1RD_0RF1RC_---0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_041_92 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD1RG_1LE0RA_1RB1LD_0LF1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD1LG_1RE0LA_1LB1RD_0RF1RC_---0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_93 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE0LA_1LA1LD_1RA0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RE_0RE0RA_1RA1RD_1LA0LG_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_94 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE0LA_1LA1LD_1RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RE_0RE0RA_1RA1RD_1LA1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_95 : ~halts (TM_from_str "1RB0RF_0RC1RA_1RD0LD_0LE1LA_1LC1RE_1RB1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LA_1LD0RD_0RE1RA_1RC1LE_1LB1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_96 : ~halts (TM_from_str "1RB0RF_0RC1RA_1RD0LD_0LE1LA_1LC1RE_1RB1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LA_1LD0RD_0RE1RA_1RC1LE_1LB1LG_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_97 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD1RG_1LE0RB_0LA0RF_0LC1LC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD1LG_1RE0LB_0RA0LF_0RC1RC_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_98 : ~halts (TM_from_str "1RB0RF_0RC1RC_0LD0LE_1RE0RG_1LA---_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LC_0RD0RE_1LE0LG_1RA---_1LA1RG_0RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_041_99 : ~halts (TM_from_str "1RB0RF_0RC1RC_0LD0LE_1RE1RA_1LA---_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LC_0RD0RE_1LE1LA_1RA---_1LA1RG_0RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
