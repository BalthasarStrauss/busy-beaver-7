(* FAR7_045.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 45/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (47%uint63, 22%uint63); (49%uint63, 23%uint63); (51%uint63, 24%uint63); (52%uint63, 25%uint63); (54%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 30%uint63); (2%uint63, 63%uint63); (2%uint63, 31%uint63); (19%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (37%uint63, 21%uint63); (2%uint63, 50%uint63); (38%uint63, 21%uint63); (2%uint63, 50%uint63); (39%uint63, 21%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (21%uint63, 12%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (2%uint63, 30%uint63); (3%uint63, 30%uint63); (4%uint63, 30%uint63); (5%uint63, 30%uint63); (6%uint63, 30%uint63); (7%uint63, 30%uint63); (8%uint63, 30%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (10%uint63, 30%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (42%uint63, 34%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (45%uint63, 37%uint63); (46%uint63, 38%uint63); (46%uint63, 38%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (26%uint63, 60%uint63); (26%uint63, 61%uint63); (26%uint63, 62%uint63); (26%uint63, 62%uint63); (28%uint63, 53%uint63); (28%uint63, 53%uint63); (10%uint63, 30%uint63); (24%uint63, 15%uint63); (24%uint63, 15%uint63); (24%uint63, 15%uint63); (24%uint63, 15%uint63); (24%uint63, 15%uint63); (24%uint63, 15%uint63); (51%uint63, 30%uint63); (52%uint63, 30%uint63); (52%uint63, 30%uint63); (54%uint63, 30%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (21%uint63, 12%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (2%uint63, 30%uint63); (3%uint63, 30%uint63); (4%uint63, 30%uint63); (5%uint63, 30%uint63); (6%uint63, 30%uint63); (7%uint63, 30%uint63); (8%uint63, 30%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (10%uint63, 30%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (42%uint63, 34%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (45%uint63, 37%uint63); (46%uint63, 38%uint63); (46%uint63, 38%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (22%uint63, 13%uint63); (28%uint63, 60%uint63); (28%uint63, 60%uint63); (24%uint63, 58%uint63); (24%uint63, 61%uint63); (24%uint63, 62%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (26%uint63, 17%uint63); (26%uint63, 17%uint63); (26%uint63, 17%uint63); (55%uint63, 30%uint63); (26%uint63, 17%uint63); (10%uint63, 30%uint63); (56%uint63, 30%uint63); (57%uint63, 30%uint63); (59%uint63, 30%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (29%uint63, 7%uint63); (47%uint63, 8%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (12%uint63, 28%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (11%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (12%uint63, 43%uint63); (15%uint63, 44%uint63); (15%uint63, 45%uint63); (15%uint63, 46%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (15%uint63, 52%uint63); (13%uint63, 53%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63); (16%uint63, 58%uint63); (11%uint63, 60%uint63); (47%uint63, 54%uint63); (47%uint63, 55%uint63); (47%uint63, 55%uint63); (16%uint63, 59%uint63); (16%uint63, 59%uint63); (14%uint63, 42%uint63); (61%uint63, 9%uint63); (61%uint63, 9%uint63); (62%uint63, 48%uint63); (63%uint63, 49%uint63); (63%uint63, 50%uint63); (63%uint63, 50%uint63); (12%uint63, 43%uint63); (11%uint63, 60%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (22%uint63, 5%uint63); (8%uint63, 7%uint63); (34%uint63, 6%uint63); (9%uint63, 12%uint63); (10%uint63, 13%uint63); (18%uint63, 14%uint63); (34%uint63, 11%uint63); (45%uint63, 15%uint63); (46%uint63, 16%uint63); (25%uint63, 28%uint63); (19%uint63, 17%uint63); (27%uint63, 21%uint63); (42%uint63, 52%uint63); (23%uint63, 39%uint63); (24%uint63, 40%uint63); (18%uint63, 26%uint63); (34%uint63, 20%uint63); (34%uint63, 33%uint63); (55%uint63, 35%uint63); (18%uint63, 31%uint63); (22%uint63, 56%uint63); (46%uint63, 29%uint63); (46%uint63, 30%uint63); (46%uint63, 47%uint63); (42%uint63, 52%uint63); (34%uint63, 36%uint63); (48%uint63, 49%uint63); (37%uint63, 40%uint63); (38%uint63, 40%uint63); (42%uint63, 52%uint63); (55%uint63, 41%uint63); (58%uint63, 28%uint63); (22%uint63, 56%uint63); (51%uint63, 57%uint63); (60%uint63, 28%uint63); (46%uint63, 43%uint63); (46%uint63, 44%uint63); (27%uint63, 61%uint63); (27%uint63, 62%uint63); (63%uint63, 57%uint63); (34%uint63, 32%uint63); (38%uint63, 40%uint63); (38%uint63, 40%uint63); (22%uint63, 56%uint63); (22%uint63, 56%uint63); (24%uint63, 40%uint63); (34%uint63, 53%uint63); (18%uint63, 31%uint63); (55%uint63, 54%uint63); (34%uint63, 59%uint63); (42%uint63, 52%uint63); (60%uint63, 28%uint63); (63%uint63, 57%uint63); (46%uint63, 47%uint63); (9%uint63, 12%uint63); (18%uint63, 31%uint63); (46%uint63, 47%uint63); (60%uint63, 28%uint63); (46%uint63, 47%uint63); (18%uint63, 31%uint63); (18%uint63, 31%uint63); (34%uint63, 59%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 18%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (52%uint63, 21%uint63); (2%uint63, 50%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (17%uint63, 21%uint63); (2%uint63, 56%uint63); (60%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (2%uint63, 57%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 3%uint63); (5%uint63, 2%uint63); (6%uint63, 2%uint63); (9%uint63, 8%uint63); (14%uint63, 10%uint63); (16%uint63, 11%uint63); (20%uint63, 15%uint63); (7%uint63, 2%uint63); (26%uint63, 13%uint63); (30%uint63, 2%uint63); (31%uint63, 2%uint63); (25%uint63, 19%uint63); (12%uint63, 2%uint63); (17%uint63, 34%uint63); (35%uint63, 2%uint63); (23%uint63, 42%uint63); (44%uint63, 21%uint63); (32%uint63, 28%uint63); (36%uint63, 2%uint63); (27%uint63, 47%uint63); (18%uint63, 2%uint63); (33%uint63, 38%uint63); (48%uint63, 24%uint63); (22%uint63, 2%uint63); (55%uint63, 52%uint63); (61%uint63, 41%uint63); (56%uint63, 37%uint63); (45%uint63, 2%uint63); (43%uint63, 49%uint63); (16%uint63, 53%uint63); (16%uint63, 54%uint63); (55%uint63, 52%uint63); (55%uint63, 52%uint63); (40%uint63, 2%uint63); (16%uint63, 58%uint63); (16%uint63, 62%uint63); (29%uint63, 2%uint63); (46%uint63, 2%uint63); (25%uint63, 51%uint63); (20%uint63, 15%uint63); (39%uint63, 2%uint63); (57%uint63, 2%uint63); (55%uint63, 52%uint63); (61%uint63, 41%uint63); (16%uint63, 62%uint63); (16%uint63, 62%uint63); (57%uint63, 2%uint63); (61%uint63, 41%uint63); (60%uint63, 2%uint63); (43%uint63, 49%uint63); (36%uint63, 2%uint63); (57%uint63, 2%uint63); (31%uint63, 2%uint63); (31%uint63, 2%uint63); (56%uint63, 37%uint63); (61%uint63, 41%uint63); (20%uint63, 15%uint63); (31%uint63, 2%uint63); (56%uint63, 63%uint63); (16%uint63, 62%uint63); (61%uint63, 41%uint63); (31%uint63, 2%uint63); (50%uint63, 2%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_045_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0RE_1LE1LD_1RA0LC_0RG1RB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0LE_1RE1RD_1LA0RC_0LG1LB_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_01 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0RE_1LE1LD_1RA0LC_1RG1RB_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0LE_1RE1RD_1LA0RC_1LG1LB_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_02 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD0RE_1LE1LD_1RA0LC_1RG1RB_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD0LE_1RE1RD_1LA0RC_1LG1LB_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_03 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RB_1LA0LC_0LF1RB_0LF1LG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LB_1RA0RC_0RF1LB_0RF1RG_1RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_04 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LA_1RF0LC_1LE0RD_---1RG_1RC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RA_1LF0RC_1RE0LD_---1LG_1LC0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_05 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LC_0RE1LE_1RA0LE_---1RG_1RC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RC_0LE1RE_1LA0RE_---1LG_1LC0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_06 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD---_0LB0LE_1LF0RC_1RG0LD_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD---_0RB0RE_1RF0LC_1LG0RD_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RG_1LE0LA_0LA0LF_0LD0LB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LG_1RE0RA_0RA0RF_0RD0RB_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LC_1RA1LE_0LC1LB_0RA1LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RC_1LA1RE_0RC1RB_0LA1RD_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LD_1LA0LE_0LC1RD_---0RD_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RD_1RA0RE_0RC1LD_---0LD_1LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LA_1RA0LE_1LC0LE_0LD0RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RA_1LA0RE_1RC0RE_0RD0LA_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LE_0RA0LC_0LF0LD_1RA0LA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RE_0LA0RC_0RF0RD_1LA0RA_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_0RE1LD_1LB1LE_1RA0RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_0LE1RD_1RB1RE_1LA0LD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_0RE1LE_1LB1LE_1RA0RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_0LE1RE_1RB1RE_1LA0LD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RE_1LA0LE_0LF1LB_0RA0LC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LE_1RA0RE_0RF1RB_0LA0RC_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_15 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RE_1LA0LE_0LF1LB_0RA0LC_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LE_1RA0RE_0RF1RB_0LA0RC_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RE_1LB0LE_0LD1LF_1LC0RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LE_1RB0RE_0RD1RF_1RC0LA_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_17 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LD_1RE1LA_0LC---_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RD_1LE1RA_0RC---_1LA1RG_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_18 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0RD_1LE1LA_1RF0LD_---1RC_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0LD_1RE1RA_1LF0RD_---1LC_1RG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_19 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1RB_1LE1LA_1RF0LD_---1RC_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1LB_1RE1RA_1LF0RD_---1LC_1RG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_20 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RD_1RA0LE_0LB1LA_0LB0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LD_1LA0RE_0RB1RA_0RB0LG_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_21 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RD_1RA0LE_0LB1LA_0LB1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LD_1LA0RE_0RB1RA_0RB1LG_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_22 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RD_1RA0LE_0LB1LA_0LF0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LD_1LA0RE_0RB1RA_0RF0LG_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_23 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RD_1RA0LE_0LB1LA_0LF1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LD_1LA0RE_0RB1RA_0RF1LG_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_24 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RD_1RA0LE_0LB1LA_0LG1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LD_1LA0RE_0RB1RA_0RG1LG_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_25 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RE_1LF1LC_---0LA_1RA0LG_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LE_1RF1RC_---0RA_1LA0RG_1RA1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_26 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LC0LD_1RA0LB_1LB0RA_0LD0RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RE_1RC0RD_1LA0RB_1RB0LA_0RD0LG_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_27 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0LE_1RA1LC_1LC0RB_---1RG_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0RE_1LA1RC_1RC0LB_---1LG_1LF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_28 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0LG_1LE0RD_0LF0LA_1RA0RC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0RG_1RE0LD_0RF0RA_1LA0LC_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_29 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0LG_1LE0RD_0LF0LA_1RA0RC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0RG_1RE0LD_0RF0RA_1LA0LC_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_30 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0RB_1RF1LE_0LD0LC_1RG---_0RB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0LB_1LF1RE_0RD0RC_1LG---_0LB1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_31 : ~halts (TM_from_str "1RB0RF_1RC1RA_0RD0RB_0LE0RG_1LA0LC_1LE0LF_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_0LD0LB_0RE0LG_1RA0RC_1RE0RF_1RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_32 : ~halts (TM_from_str "1RB0RF_1RC1RA_0RD0RB_0LE1RG_1LA0LC_1LE0LF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_0LD0LB_0RE1LG_1RA0RC_1RE0RF_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_33 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_0RB0RA_0LF0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_0LB0LA_0RF0LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_34 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_0RB0RA_0LF0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_0LB0LA_0RF0LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_35 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_0LF0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_0LB0LD_0RF0LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_36 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_1RF0RA_0LF0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_1LF0LA_0RF0LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_37 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_1RF0RD_0LF0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_1LF0LD_0RF0LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_38 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_0LF0RE_1RG0RC_0LE0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0LG_0RF0LE_1LG0LC_0RE0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_39 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_1LA0LE_0LC1LD_1RB0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0LG_1RA0RE_0RC1RD_1LB0RD_1LF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_40 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LE_1RG0LC_1RA0RG_1LF0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RE_1LG0RC_1LA0LG_1RF0LD_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_41 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RG_0LF0RE_1RG0RC_0LE0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1LG_0RF0LE_1LG0LC_0RE0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_42 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD0LD_1RE1LA_0LC---_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LA_1LD0RD_1LE1RA_0RC---_1LA1RG_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_43 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RA_1LA0LE_1RG1RD_0RE0LC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LA_1RA0RE_1LG1LD_0LE0RC_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_44 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RA_1LA1LE_0LC0RF_0RG0LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LA_1RA1RE_0RC0LF_0LG0RC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_45 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD0RA_1LE0LA_0LG0LA_0LD---_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD0LA_1RE0RA_0RG0RA_0RD---_0RC1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_46 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD0RA_1LE0RC_0LA0LD_0LG---_0LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD0LA_1RE0LC_0RA0RD_0RG---_0RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_47 : ~halts (TM_from_str "1RB0RF_1RC1RC_1LD0LE_1LE1RD_1RF1LC_1RG0RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LC_1RD0RE_1RE1LD_1LF1RC_1LG0LA_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_48 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LC0LD_0RA0LE_0LF0RB_1RG0LB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RC0RD_0LA0RE_0RF0LB_1LG0RB_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_49 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0LE_1RB1RE_---1LA_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0RE_1LB1LE_---1RA_1LA1RG_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_50 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0RA_1LE1LD_1RB0LC_1RG1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LE_0RD0LA_1RE1RD_1LB0RC_1LG1RB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_51 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0RA_1LE0LD_1LA0RB_1LF0LG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0LA_1RE0RD_1RA0LB_1RF0RG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_52 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0RB_1LA0LC_1RG1RD_1RC0LF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0LB_1RA0RC_1LG1LD_1LC0RF_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_53 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RE_0LG1LC_---1RF_1RA0LD_0RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LE_0RG1RC_---1LF_1LA0RD_0LG0RF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_54 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0LE_1RA1LE_0LE0LF_1LC0RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD0RE_1LA1RE_0RE0RF_1RC0LD_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_55 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LF_1RE0LE_1LD1LC_0LB1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0RF_1LE0RE_1RD1RC_0RB1RA_0LB---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_56 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LF_1RE0LE_1LD1LC_1LA1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0RF_1LE0RE_1RD1RC_1RA1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_57 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LF_1RE0LE_1LD1LC_1RD1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0RF_1LE0RE_1RD1RC_1LD1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_58 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LA_0LA0LE_0LC0RE_1RA0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RA_0RA0RE_0RC0LE_1LA0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_59 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LA_0LA0LE_0LC1LD_1RA0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RA_0RA0RE_0RC1RD_1LA0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_60 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LE_0RA0LC_0LF0LD_1RA0LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RE_0LA0RC_0RF0RD_1LA0RA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_61 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LF_0LF0LE_0LC0RE_1RA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RF_0RF0RE_0RC0LE_1LA0RF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_62 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LF_1RC0LE_0LC0RE_1RA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RF_1LC0RE_0RC0LE_1LA0RF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_63 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LE_1LC0RC_1RB1LF_1RA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD0RE_1RC0LC_1LB1RF_1LA0RB_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_64 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD---_1LE0LA_1RF0LD_1RD1RG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RB0LC_1LD---_1RE0RA_1LF0RD_1LD1LG_1LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_65 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1LE0RG_1RF0RF_0RA1RE_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1RC_1RE0LG_1LF0LF_0LA1LE_1RG0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_66 : ~halts (TM_from_str "1RB0RG_0LC0LB_1RA0RD_1RE0RE_1RF1RC_1LB1LF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RB_1LA0LD_1LE0LE_1LF1LC_1RB1RF_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_67 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RE0LD_0RC1LB_1RF1RA_1LC0RB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LE0RD_0LC1RB_1LF1LA_1RC0LB_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_68 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RE0LD_0RC1LB_1RF1RA_1LC0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LE0RD_0LC1RB_1LF1LA_1RC0LB_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_69 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RE0LD_0RC1LB_1RF1RA_1LC0RB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LE0RD_0LC1RB_1LF1LA_1RC0LB_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_70 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RE0LD_0RC1LB_1RF1RA_1LC0RB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LE0RD_0LC1RB_1LF1LA_1RC0LB_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_71 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RF0LD_1LE1LB_1LB0RA_0RE---_0RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RE_1LF0RD_1RE1RB_1RB0LA_0LE---_0LE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_72 : ~halts (TM_from_str "1RB0RG_0LC0LF_0LD1LD_1RE0LB_1RA0RD_1LB0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0RF_0RD1RD_1LE0RB_1LA0LD_1RB0LA_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_73 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_1LE1LC_0RF1LB_---0LB_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_1RE1RC_0LF1RB_---0RB_0LE0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_74 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_1LE1LD_0RF1LB_---0LB_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_1RE1RD_0LF1RB_---0RB_0LE0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_75 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1RE---_0LF0RC_1LA1LB_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1LE---_0RF0LC_1RA1RB_0RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_76 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF1RD_1LD0LE_1LB1RG_1RA0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RF1LD_1RD0RE_1RB1LG_1LA0RB_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_77 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LG1RD_1RE---_1LF1RC_0LC0LF_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RG1LD_1LE---_1RF1LC_0RC0RF_1RA0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_78 : ~halts (TM_from_str "1RB0RG_0LC0RB_1LF0RD_1RE1LE_1RC0RG_0LA0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LB_1RF0LD_1LE1RE_1LC0LG_0RA0RB_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_79 : ~halts (TM_from_str "1RB0RG_0LC0RB_1LG0RD_0RE---_1RF0LB_1LE0RC_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LB_1RG0LD_0LE---_1LF0RB_1RE0LC_1LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_80 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RA1LD_0LE0LF_1LB0RC_0RE0LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LB_1LA1RD_0RE0RF_1RB0LC_0LE0RA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_81 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE1LD_1RB0LB_1LF0RA_1RB0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE1RD_1LB0RB_1RF0LA_1LB0RD_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_82 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LE1LD_1LC0LA_1RF0RE_---1RA_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RE1RD_1RC0RA_1LF0LE_---1LA_0RA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_83 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_1LC0RA_1RA1RF_1RA---_1RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RA0RD_1RC0LA_1LA1LF_1LA---_1LD0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_84 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_1LC0RA_1RA1RF_1RD---_1RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RA0RD_1RC0LA_1LA1LF_1LD---_1LD0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_85 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RA1LD_1LB0LF_1RB1RA_0LA0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LA1RD_1RB0RF_1LB1LA_0RA0RB_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_86 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1LD_1LC1LF_---1RF_1RA1LB_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LB1RD_1RC1RF_---1LF_1LA1RB_1LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_87 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RE1LD_1LB0LF_1RB1RA_0LA0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LE_1LE1RD_1RB0RF_1LB1LA_0RA0RB_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_88 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LE1RD_0RE---_1LF0LC_0LG0LA_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LF_0RE1LD_0LE---_1RF0RC_0RG0RA_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_89 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1LC_1RA0LE_1RC1LA_0LC1RE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LD1RC_1LA0RE_1LC1RA_0RC1LE_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_045_90 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_1LE1LB_1RF1RE_---0LG_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_1RE1RB_1LF1LE_---0RG_1RB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_91 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RD1LC_0RE1LE_---0LF_1LG0LA_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1RA_1LD1RC_0LE1RE_---0RF_1RG0RA_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_92 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF0LD_1LE1LA_0RB1RC_0RG---_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF0RD_1RE1RA_0LB1LC_0LG---_1RA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_045_93 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1RC_0LE0LB_1RF0RE_0LB0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RD1LC_0RE0RB_1LF0LE_0RB0LA_1LD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_94 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LF0RD_1LA---_1LA0LB_1RA0LE_0RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RF0LD_1RA---_1RA0RB_1LA0RE_0LF0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_045_95 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LF1RD_1LE---_1LA0LB_1RA0LE_0RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RF1LD_1RE---_1RA0RB_1LA0RE_0LF0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_96 : ~halts (TM_from_str "1RB0RG_0LC1RA_0LE0LD_1LB0RF_1LA1LC_1RD---_0RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LA_0RE0RD_1RB0LF_1RA1RC_1LD---_0LD1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_97 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RF1LD_0LE1LF_1RA0LF_1RE0LA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LC_0LF1RD_0RE1RF_1LA0RF_1LE0RA_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_98 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RD0LD_1RA1RE_1LF---_0RD0LG_0LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LC_1LD0RD_1LA1LE_1RF---_0LD0RG_0RF0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_045_99 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LA1LD_1LC1LF_---1RD_1RA0LA_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RA1RD_1RC1RF_---1LD_1LA0RA_1LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
