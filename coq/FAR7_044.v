(* FAR7_044.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 44/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (33%uint63, 21%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (35%uint63, 34%uint63); (22%uint63, 58%uint63); (36%uint63, 48%uint63); (40%uint63, 49%uint63); (41%uint63, 50%uint63); (42%uint63, 51%uint63); (43%uint63, 52%uint63); (45%uint63, 53%uint63); (47%uint63, 54%uint63); (47%uint63, 54%uint63); (23%uint63, 58%uint63); (24%uint63, 58%uint63); (25%uint63, 58%uint63); (33%uint63, 30%uint63); (22%uint63, 58%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (26%uint63, 58%uint63); (27%uint63, 58%uint63); (28%uint63, 58%uint63); (33%uint63, 37%uint63); (33%uint63, 38%uint63); (33%uint63, 39%uint63); (33%uint63, 44%uint63); (29%uint63, 58%uint63); (33%uint63, 46%uint63); (29%uint63, 58%uint63); (33%uint63, 46%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (15%uint63, 60%uint63); (20%uint63, 10%uint63); (18%uint63, 8%uint63); (13%uint63, 62%uint63); (17%uint63, 57%uint63); (16%uint63, 59%uint63); (15%uint63, 60%uint63); (14%uint63, 55%uint63); (15%uint63, 60%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (13%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 10%uint63); (25%uint63, 12%uint63); (14%uint63, 49%uint63); (26%uint63, 36%uint63); (27%uint63, 40%uint63); (29%uint63, 41%uint63); (32%uint63, 42%uint63); (33%uint63, 43%uint63); (35%uint63, 44%uint63); (37%uint63, 45%uint63); (39%uint63, 46%uint63); (39%uint63, 46%uint63); (15%uint63, 49%uint63); (16%uint63, 49%uint63); (17%uint63, 49%uint63); (25%uint63, 22%uint63); (25%uint63, 23%uint63); (25%uint63, 24%uint63); (18%uint63, 49%uint63); (25%uint63, 28%uint63); (19%uint63, 49%uint63); (20%uint63, 49%uint63); (25%uint63, 30%uint63); (25%uint63, 31%uint63); (21%uint63, 49%uint63); (25%uint63, 34%uint63); (53%uint63, 58%uint63); (25%uint63, 38%uint63); (21%uint63, 49%uint63); (25%uint63, 38%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (53%uint63, 63%uint63); (13%uint63, 51%uint63); (13%uint63, 62%uint63); (13%uint63, 50%uint63); (13%uint63, 47%uint63); (13%uint63, 57%uint63); (13%uint63, 10%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (13%uint63, 62%uint63); (13%uint63, 62%uint63); (13%uint63, 48%uint63); (13%uint63, 60%uint63); (27%uint63, 40%uint63); (13%uint63, 47%uint63); (27%uint63, 40%uint63); (13%uint63, 52%uint63); (13%uint63, 60%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (13%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 10%uint63); (25%uint63, 12%uint63); (14%uint63, 48%uint63); (26%uint63, 27%uint63); (28%uint63, 39%uint63); (31%uint63, 41%uint63); (33%uint63, 42%uint63); (34%uint63, 43%uint63); (37%uint63, 44%uint63); (38%uint63, 45%uint63); (40%uint63, 46%uint63); (40%uint63, 46%uint63); (15%uint63, 48%uint63); (16%uint63, 48%uint63); (17%uint63, 48%uint63); (25%uint63, 22%uint63); (25%uint63, 23%uint63); (14%uint63, 54%uint63); (25%uint63, 24%uint63); (18%uint63, 48%uint63); (19%uint63, 48%uint63); (25%uint63, 29%uint63); (20%uint63, 48%uint63); (25%uint63, 30%uint63); (25%uint63, 32%uint63); (21%uint63, 48%uint63); (21%uint63, 48%uint63); (25%uint63, 35%uint63); (25%uint63, 36%uint63); (14%uint63, 56%uint63); (25%uint63, 36%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (13%uint63, 60%uint63); (13%uint63, 50%uint63); (13%uint63, 53%uint63); (13%uint63, 49%uint63); (13%uint63, 52%uint63); (13%uint63, 10%uint63); (13%uint63, 47%uint63); (13%uint63, 57%uint63); (13%uint63, 53%uint63); (13%uint63, 57%uint63); (13%uint63, 55%uint63); (13%uint63, 52%uint63); (13%uint63, 60%uint63); (13%uint63, 51%uint63); (13%uint63, 53%uint63); (14%uint63, 54%uint63); (34%uint63, 43%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 6%uint63); (7%uint63, 14%uint63); (3%uint63, 2%uint63); (8%uint63, 16%uint63); (3%uint63, 4%uint63); (20%uint63, 21%uint63); (3%uint63, 13%uint63); (3%uint63, 15%uint63); (27%uint63, 35%uint63); (28%uint63, 37%uint63); (29%uint63, 38%uint63); (30%uint63, 39%uint63); (53%uint63, 61%uint63); (20%uint63, 22%uint63); (54%uint63, 62%uint63); (20%uint63, 24%uint63); (47%uint63, 51%uint63); (48%uint63, 52%uint63); (48%uint63, 52%uint63); (3%uint63, 9%uint63); (23%uint63, 21%uint63); (25%uint63, 21%uint63); (3%uint63, 10%uint63); (26%uint63, 21%uint63); (3%uint63, 11%uint63); (3%uint63, 12%uint63); (3%uint63, 31%uint63); (3%uint63, 32%uint63); (3%uint63, 33%uint63); (3%uint63, 34%uint63); (55%uint63, 62%uint63); (56%uint63, 62%uint63); (57%uint63, 62%uint63); (58%uint63, 62%uint63); (20%uint63, 36%uint63); (43%uint63, 21%uint63); (20%uint63, 40%uint63); (20%uint63, 41%uint63); (20%uint63, 42%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (3%uint63, 19%uint63); (3%uint63, 49%uint63); (3%uint63, 49%uint63); (58%uint63, 62%uint63); (46%uint63, 21%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (30%uint63, 39%uint63); (30%uint63, 39%uint63); (20%uint63, 24%uint63); (20%uint63, 24%uint63); (54%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 8%uint63); (5%uint63, 9%uint63); (18%uint63, 14%uint63); (20%uint63, 15%uint63); (21%uint63, 16%uint63); (30%uint63, 38%uint63); (24%uint63, 17%uint63); (25%uint63, 19%uint63); (2%uint63, 8%uint63); (3%uint63, 8%uint63); (27%uint63, 22%uint63); (28%uint63, 23%uint63); (29%uint63, 26%uint63); (29%uint63, 26%uint63); (4%uint63, 8%uint63); (6%uint63, 8%uint63); (7%uint63, 8%uint63); (10%uint63, 8%uint63); (31%uint63, 38%uint63); (11%uint63, 8%uint63); (32%uint63, 38%uint63); (33%uint63, 38%uint63); (12%uint63, 8%uint63); (13%uint63, 8%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (13%uint63, 8%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (30%uint63, 39%uint63); (30%uint63, 40%uint63); (30%uint63, 41%uint63); (30%uint63, 42%uint63); (30%uint63, 43%uint63); (30%uint63, 44%uint63); (30%uint63, 45%uint63); (30%uint63, 45%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (18%uint63, 14%uint63); (25%uint63, 19%uint63); (25%uint63, 19%uint63); (25%uint63, 19%uint63); (25%uint63, 19%uint63); (21%uint63, 16%uint63); (21%uint63, 16%uint63); (21%uint63, 16%uint63); (21%uint63, 16%uint63); (21%uint63, 16%uint63); (21%uint63, 16%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 18%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (3%uint63, 16%uint63); (38%uint63, 19%uint63); (39%uint63, 20%uint63); (40%uint63, 28%uint63); (45%uint63, 6%uint63); (46%uint63, 7%uint63); (41%uint63, 34%uint63); (42%uint63, 35%uint63); (43%uint63, 36%uint63); (44%uint63, 37%uint63); (44%uint63, 37%uint63); (55%uint63, 8%uint63); (3%uint63, 21%uint63); (17%uint63, 18%uint63); (22%uint63, 18%uint63); (23%uint63, 18%uint63); (62%uint63, 11%uint63); (3%uint63, 24%uint63); (3%uint63, 25%uint63); (62%uint63, 12%uint63); (62%uint63, 13%uint63); (3%uint63, 27%uint63); (62%uint63, 14%uint63); (26%uint63, 18%uint63); (3%uint63, 32%uint63); (3%uint63, 33%uint63); (3%uint63, 33%uint63); (62%uint63, 15%uint63); (62%uint63, 15%uint63); (29%uint63, 18%uint63); (30%uint63, 18%uint63); (31%uint63, 18%uint63); (31%uint63, 18%uint63); (3%uint63, 49%uint63); (3%uint63, 50%uint63); (3%uint63, 50%uint63); (3%uint63, 50%uint63); (3%uint63, 50%uint63); (3%uint63, 50%uint63); (3%uint63, 50%uint63); (3%uint63, 47%uint63); (3%uint63, 48%uint63); (57%uint63, 51%uint63); (58%uint63, 52%uint63); (55%uint63, 53%uint63); (55%uint63, 54%uint63); (39%uint63, 20%uint63); (39%uint63, 20%uint63); (40%uint63, 28%uint63); (40%uint63, 28%uint63); (3%uint63, 56%uint63); (58%uint63, 60%uint63); (3%uint63, 59%uint63); (3%uint63, 61%uint63); (58%uint63, 52%uint63); (39%uint63, 20%uint63); (58%uint63, 52%uint63); (3%uint63, 56%uint63); (39%uint63, 20%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (18%uint63, 7%uint63); (44%uint63, 4%uint63); (8%uint63, 12%uint63); (45%uint63, 6%uint63); (9%uint63, 15%uint63); (22%uint63, 11%uint63); (51%uint63, 10%uint63); (53%uint63, 13%uint63); (23%uint63, 30%uint63); (22%uint63, 19%uint63); (18%uint63, 16%uint63); (27%uint63, 36%uint63); (21%uint63, 34%uint63); (18%uint63, 20%uint63); (32%uint63, 41%uint63); (25%uint63, 48%uint63); (45%uint63, 14%uint63); (22%uint63, 28%uint63); (47%uint63, 55%uint63); (53%uint63, 33%uint63); (45%uint63, 17%uint63); (53%uint63, 24%uint63); (50%uint63, 36%uint63); (53%uint63, 38%uint63); (37%uint63, 48%uint63); (53%uint63, 29%uint63); (22%uint63, 46%uint63); (59%uint63, 36%uint63); (18%uint63, 57%uint63); (49%uint63, 48%uint63); (45%uint63, 26%uint63); (27%uint63, 36%uint63); (18%uint63, 35%uint63); (47%uint63, 55%uint63); (18%uint63, 57%uint63); (53%uint63, 58%uint63); (27%uint63, 36%uint63); (8%uint63, 12%uint63); (8%uint63, 12%uint63); (22%uint63, 19%uint63); (8%uint63, 12%uint63); (8%uint63, 12%uint63); (44%uint63, 39%uint63); (44%uint63, 40%uint63); (22%uint63, 46%uint63); (45%uint63, 31%uint63); (18%uint63, 54%uint63); (53%uint63, 58%uint63); (53%uint63, 52%uint63); (44%uint63, 42%uint63); (59%uint63, 36%uint63); (44%uint63, 43%uint63); (47%uint63, 55%uint63); (22%uint63, 19%uint63); (49%uint63, 48%uint63); (47%uint63, 55%uint63); (27%uint63, 36%uint63); (53%uint63, 61%uint63); (25%uint63, 48%uint63); (59%uint63, 36%uint63); (49%uint63, 48%uint63); (25%uint63, 48%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_044_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1LA_1LE1RD_1RA1LC_0RG0RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_0RD1RA_1RE1LD_1LA1RC_0LG0LD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1LA_1LE1RD_1RA1LC_1RG0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_0RD1RA_1RE1LD_1LA1RC_1LG0LD_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_02 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA1LA_0RG0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA1RA_0LG0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA1LA_1LB0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA1RA_1RB0LG_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA1LA_1LB1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA1RA_1RB1LG_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_05 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA1LA_1LB1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA1RA_1RB1LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA1LA_1RG0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA1RA_1LG0LD_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_11 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE0LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_15 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_16 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_17 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_18 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_19 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_20 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_21 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_22 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_23 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LE1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RE1LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_24 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_1LG0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_1RG0LG_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_25 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1LC_1LF1LB_0RE0RD_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD1RC_1RF1RB_0LE0LD_1LG0RD_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_26 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RB_1LB0LA_0LD0RE_1RG---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LB_1RB0RA_0RD0LE_1LG---_0LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_27 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RB_1LB0LA_0LD1LB_1RG---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LB_1RB0RA_0RD1RB_1LG---_0LC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_28 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RB_1LB0LA_0LD1LB_1RG---_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LB_1RB0RA_0RD1RB_1LG---_0LC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_29 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0LE_1RE0LC_0LB0RA_1LE1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0RE_1LE0RC_0RB0LA_1RE1LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_30 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RE_1LB0LC_1RA1LB_0LD0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LE_1RB0RC_1LA1RB_0RD0LG_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_31 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RE_1LB0LC_1RA1LG_0LD0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LE_1RB0RC_1LA1RG_0RD0LG_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_32 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD---_1LE0LB_0LF1LA_1RG0LD_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD---_1RE0RB_0RF1RA_1LG0RD_0LA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_33 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RE_1LB0LE_0LA0LD_1RG---_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LE_1RB0RE_0RA0RD_1LG---_0LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_34 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0LD_1LE0RB_1LG1RA_1LE---_0LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0RD_1RE0LB_1RG1LA_1RE---_0RA1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_35 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LC_1RA1LE_1LC0LB_0RG0LD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1RC_1LA1RE_1RC0RB_0LG0RD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_36 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LC_1RA1LE_1LC0LB_1RG0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1RC_1LA1RE_1RC0RB_1LG0RD_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_37 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LC_1RA1LE_1RC0LB_1RG0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1RC_1LA1RE_1LC0RB_1LG0RD_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_38 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0LB_1LE0LA_1LA1LD_0RG0LD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0RB_1RE0RA_1RA1RD_0LG0RD_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_39 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0LB_1LE0LA_1LA1LD_0RG0LD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0RB_1RE0RA_1RA1RD_0LG0RD_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_40 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0LG_1LE0LG_0LA0LB_0LD---_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0RG_1RE0RG_0RA0RB_0RD---_1RB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_41 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RB_0LE1RE_1LF---_0LG0LC_1LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LB_0RE1LE_1RF---_0RG0RC_1RA0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_42 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LE_0LA0LB_0RG---_0LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RE_0RA0RB_0LG---_0RD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_43 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LD0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RD0LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_44 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RD1LG_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_45 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LD1RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RD1LG_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_46 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LG---_1LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RG---_1RE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_47 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LG---_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RG---_1RE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_48 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LF_0LA0LB_0LG---_1LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RF_0RA0RB_0RG---_1RE1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_49 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_0LD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_0RD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_50 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_51 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_52 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_1RG0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_53 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_1RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_54 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LD---_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RD---_1LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_55 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RE_1LE1RA_1LA---_0LB0LG_1LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LE_1RE1LA_1RA---_0RB0RG_1RF0RG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_56 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LE_0LA0LB_0RG---_0LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RE_0RA0RB_0LG---_0RD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_57 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LF_0LA0LB_0LG---_1LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RF_0RA0RB_0RG---_1RE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_58 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LF_0LA0LB_0LG---_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RF_0RA0RB_0RG---_1RE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_59 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LD---_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RD---_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_60 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LD---_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RD---_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_61 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LD---_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RD---_1RG0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_62 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LD---_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RD---_1RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_63 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LD---_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RD---_1LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_64 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RF_1LE0LG_0LA0LB_0LD---_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LF_1RE0RG_0RA0RB_0RD---_1RB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_65 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LC1LD_1LE0LE_1RB0LB_0RG1RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RC1RD_1RE0RE_1LB0RB_0LG1LF_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_66 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_1RE0LC_1RD0LA_1RG---_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_1LE0RC_1LD0RA_1LG---_0LB1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_044_67 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_1RE0LC_1RE0LA_1RG---_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_1LE0RC_1LE0RA_1LG---_0LB1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_68 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_1LA1LC_0LB0LD_1RG1RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RE_1RA1RC_0RB0RD_1LG1LE_---1LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_69 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RB_0LE0LC_1LA0LF_0RD1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LB_0RE0RC_1RA0RF_0LD1LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_70 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LC_0LB0LE_1LA1LB_0RG0LE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RC_0RB0RE_1RA1RB_0LG0RE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_71 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LC_0LB0LE_1LA1LB_1RG0LE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RC_0RB0RE_1RA1RB_1LG0RE_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_72 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LC_1LE0LC_1LA1RD_1RG1LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RC_1RE0RC_1RA1LD_1LG1RF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_73 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RE_0LE0LD_1LF0RG_1LA0RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LE_0RE0RD_1RF0LG_1RA0LA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_74 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RE_0LE0LD_1LF1RG_1LA0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LE_0RE0RD_1RF1LG_1RA0LA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_75 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LE1RB_1LC1LE_0RE1LE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RE1LB_1RC1RE_0LE1RE_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_76 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LE1RB_1LC1LE_0RE1LF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RE1LB_1RC1RE_0LE1RF_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_77 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1LE_1RE---_1LF1LG_1RA0LE_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1RE_1LE---_1RF1RG_1LA0RE_0RC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_78 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LE_1RA1RE_1LF1LC_1RG1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0RE_1LA1LE_1RF1RC_1LG1RE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_79 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_0LE1LD_1LB1LD_1LF0LG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_0RE1RD_1RB1RD_1RF0RG_0RE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_80 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_0LE1LD_1LB1LD_1LF0LG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_0RE1RD_1RB1RD_1RF0RG_0LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_81 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_0LE1LD_1LB1RC_1LF0LG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_0RE1RD_1RB1LC_1RF0RG_0RE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_82 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_0LE1LD_1LB1RC_1LF0LG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_0RE1RD_1RB1LC_1RF0RG_0LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_044_83 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_1LB1LE_0LD1LE_1LF0LG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_1RB1RE_0RD1RE_1RF0RG_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_84 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LF_1LE0RA_0LA0RC_0LD1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_0LD0RF_1RE0LA_0RA0LC_0RD1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_85 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RA_0LB0LE_1LB0LC_0LD0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0LA_0RB0RE_1RB0RC_0RD0LG_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_86 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RA_0LB0LE_1LB0LC_1RG0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0LA_0RB0RE_1RB0RC_1LG0RD_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_87 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RE_0LF0LC_1RB1RG_1LA0LF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0LE_0RF0RC_1LB1LG_1RA0RF_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_88 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LB1RD_1LE0RA_1LF1LE_0RG0LE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LC_1RB1LD_1RE0LA_1RF1RE_0LG0RE_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_89 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1LE_1RG0LC_1RA0RG_1LF0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1RE_1LG0RC_1LA0LG_1RF0LD_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_90 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RC_1RA1LE_0LC0LD_0RG1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LC_1LA1RE_0RC0RD_0LG1RE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_91 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0LE_1LE1RD_1RA1LC_0RG1LC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD0RE_1RE1LD_1LA1RC_0LG1RC_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_92 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_0LF0RE_---1LD_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_0RF0LE_---1RD_1LA1RG_0RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_93 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_0LF0RE_---1LD_1RA1LG_0RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_0RF0LE_---1RD_1LA1RG_0LE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_94 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_0LF0RE_---1LD_1RA1LG_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_0RF0LE_---1RD_1LA1RG_1LE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_95 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_0LF1RE_---1LA_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_0RF1LE_---1RA_1LA1RG_0RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_96 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0LG_1LE0RD_0LF0LA_1RA0RC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0RG_1RE0LD_0RF0RA_1LA0LC_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_044_97 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0LG_1LE0RD_0LF0LA_1RA0RC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0RG_1RE0LD_0RF0RA_1LA0LC_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_98 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0RE_1LE1LD_1RA0LC_0RG0LG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0LE_1RE1RD_1LA0RC_0LG0RG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_044_99 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0RE_1LE1LD_1RA0LC_0RG1RB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0LE_1RE1RD_1LA0RC_0LG1LB_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
