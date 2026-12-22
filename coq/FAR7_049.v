(* FAR7_049.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 49/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (30%uint63, 21%uint63); (52%uint63, 22%uint63); (54%uint63, 33%uint63); (55%uint63, 35%uint63); (56%uint63, 37%uint63); (57%uint63, 39%uint63); (58%uint63, 41%uint63); (58%uint63, 45%uint63); (58%uint63, 49%uint63); (58%uint63, 49%uint63); (53%uint63, 23%uint63); (53%uint63, 36%uint63); (13%uint63, 34%uint63); (15%uint63, 28%uint63); (18%uint63, 32%uint63); (17%uint63, 25%uint63); (20%uint63, 10%uint63); (16%uint63, 26%uint63); (15%uint63, 40%uint63); (30%uint63, 21%uint63); (18%uint63, 50%uint63); (19%uint63, 27%uint63); (53%uint63, 36%uint63); (14%uint63, 24%uint63); (53%uint63, 36%uint63); (13%uint63, 43%uint63); (53%uint63, 36%uint63); (53%uint63, 47%uint63); (53%uint63, 36%uint63); (16%uint63, 42%uint63); (53%uint63, 36%uint63); (17%uint63, 31%uint63); (14%uint63, 29%uint63); (18%uint63, 50%uint63); (53%uint63, 36%uint63); (16%uint63, 42%uint63); (13%uint63, 51%uint63); (15%uint63, 46%uint63); (53%uint63, 36%uint63); (19%uint63, 27%uint63); (14%uint63, 48%uint63); (30%uint63, 21%uint63); (52%uint63, 38%uint63); (30%uint63, 21%uint63); (30%uint63, 21%uint63); (30%uint63, 21%uint63); (30%uint63, 21%uint63); (30%uint63, 21%uint63); (53%uint63, 47%uint63); (13%uint63, 34%uint63); (53%uint63, 47%uint63); (53%uint63, 47%uint63); (53%uint63, 47%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (40%uint63, 21%uint63); (57%uint63, 23%uint63); (59%uint63, 42%uint63); (61%uint63, 44%uint63); (61%uint63, 45%uint63); (61%uint63, 46%uint63); (61%uint63, 48%uint63); (61%uint63, 53%uint63); (61%uint63, 54%uint63); (61%uint63, 54%uint63); (41%uint63, 24%uint63); (18%uint63, 26%uint63); (56%uint63, 34%uint63); (13%uint63, 27%uint63); (15%uint63, 30%uint63); (19%uint63, 32%uint63); (14%uint63, 25%uint63); (18%uint63, 35%uint63); (17%uint63, 22%uint63); (16%uint63, 29%uint63); (18%uint63, 35%uint63); (20%uint63, 10%uint63); (14%uint63, 36%uint63); (13%uint63, 33%uint63); (19%uint63, 32%uint63); (15%uint63, 38%uint63); (14%uint63, 50%uint63); (16%uint63, 39%uint63); (17%uint63, 28%uint63); (40%uint63, 52%uint63); (57%uint63, 43%uint63); (58%uint63, 34%uint63); (56%uint63, 47%uint63); (60%uint63, 34%uint63); (62%uint63, 34%uint63); (62%uint63, 34%uint63); (13%uint63, 37%uint63); (62%uint63, 34%uint63); (16%uint63, 51%uint63); (15%uint63, 49%uint63); (17%uint63, 31%uint63); (41%uint63, 24%uint63); (62%uint63, 34%uint63); (62%uint63, 34%uint63); (15%uint63, 30%uint63); (57%uint63, 43%uint63); (40%uint63, 52%uint63); (57%uint63, 43%uint63); (40%uint63, 52%uint63); (57%uint63, 43%uint63); (40%uint63, 52%uint63); (57%uint63, 43%uint63); (14%uint63, 50%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (16%uint63, 2%uint63); (18%uint63, 3%uint63); (18%uint63, 4%uint63); (18%uint63, 5%uint63); (18%uint63, 6%uint63); (18%uint63, 7%uint63); (18%uint63, 8%uint63); (18%uint63, 9%uint63); (18%uint63, 10%uint63); (18%uint63, 10%uint63); (23%uint63, 24%uint63); (28%uint63, 27%uint63); (30%uint63, 31%uint63); (14%uint63, 17%uint63); (34%uint63, 37%uint63); (14%uint63, 22%uint63); (16%uint63, 11%uint63); (14%uint63, 25%uint63); (42%uint63, 50%uint63); (43%uint63, 51%uint63); (48%uint63, 53%uint63); (16%uint63, 12%uint63); (14%uint63, 29%uint63); (18%uint63, 33%uint63); (16%uint63, 13%uint63); (48%uint63, 53%uint63); (18%uint63, 40%uint63); (14%uint63, 36%uint63); (16%uint63, 15%uint63); (14%uint63, 38%uint63); (18%uint63, 45%uint63); (18%uint63, 35%uint63); (18%uint63, 32%uint63); (14%uint63, 47%uint63); (18%uint63, 41%uint63); (16%uint63, 19%uint63); (18%uint63, 58%uint63); (16%uint63, 20%uint63); (18%uint63, 44%uint63); (18%uint63, 39%uint63); (18%uint63, 60%uint63); (14%uint63, 56%uint63); (14%uint63, 57%uint63); (18%uint63, 52%uint63); (18%uint63, 46%uint63); (18%uint63, 49%uint63); (16%uint63, 21%uint63); (14%uint63, 57%uint63); (18%uint63, 55%uint63); (18%uint63, 62%uint63); (18%uint63, 63%uint63); (18%uint63, 60%uint63); (18%uint63, 63%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (16%uint63, 26%uint63); (16%uint63, 26%uint63); (18%uint63, 54%uint63); (18%uint63, 55%uint63); (18%uint63, 9%uint63); (18%uint63, 59%uint63); (18%uint63, 61%uint63); (18%uint63, 61%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (34%uint63, 7%uint63); (16%uint63, 15%uint63); (18%uint63, 17%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (35%uint63, 55%uint63); (38%uint63, 21%uint63); (39%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (50%uint63, 29%uint63); (51%uint63, 30%uint63); (51%uint63, 30%uint63); (34%uint63, 19%uint63); (5%uint63, 32%uint63); (34%uint63, 20%uint63); (5%uint63, 33%uint63); (36%uint63, 56%uint63); (37%uint63, 57%uint63); (34%uint63, 25%uint63); (34%uint63, 26%uint63); (34%uint63, 27%uint63); (34%uint63, 28%uint63); (46%uint63, 62%uint63); (47%uint63, 63%uint63); (48%uint63, 63%uint63); (49%uint63, 63%uint63); (34%uint63, 31%uint63); (34%uint63, 31%uint63); (49%uint63, 63%uint63); (53%uint63, 17%uint63); (54%uint63, 17%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (5%uint63, 11%uint63); (5%uint63, 41%uint63); (5%uint63, 43%uint63); (5%uint63, 44%uint63); (58%uint63, 17%uint63); (5%uint63, 45%uint63); (59%uint63, 17%uint63); (60%uint63, 17%uint63); (61%uint63, 17%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 52%uint63); (5%uint63, 52%uint63); (61%uint63, 17%uint63); (5%uint63, 33%uint63); (5%uint63, 33%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63); (5%uint63, 33%uint63); (5%uint63, 33%uint63); (5%uint63, 33%uint63); (5%uint63, 33%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (9%uint63, 3%uint63); (12%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (14%uint63, 11%uint63); (15%uint63, 18%uint63); (17%uint63, 23%uint63); (4%uint63, 10%uint63); (24%uint63, 27%uint63); (33%uint63, 16%uint63); (4%uint63, 13%uint63); (31%uint63, 41%uint63); (4%uint63, 19%uint63); (4%uint63, 34%uint63); (40%uint63, 20%uint63); (4%uint63, 35%uint63); (9%uint63, 22%uint63); (37%uint63, 58%uint63); (50%uint63, 28%uint63); (32%uint63, 52%uint63); (12%uint63, 21%uint63); (9%uint63, 25%uint63); (4%uint63, 35%uint63); (12%uint63, 26%uint63); (39%uint63, 53%uint63); (9%uint63, 30%uint63); (50%uint63, 36%uint63); (47%uint63, 56%uint63); (12%uint63, 29%uint63); (4%uint63, 35%uint63); (4%uint63, 42%uint63); (4%uint63, 38%uint63); (48%uint63, 23%uint63); (49%uint63, 23%uint63); (50%uint63, 46%uint63); (4%uint63, 35%uint63); (37%uint63, 58%uint63); (4%uint63, 51%uint63); (4%uint63, 45%uint63); (9%uint63, 43%uint63); (55%uint63, 58%uint63); (12%uint63, 44%uint63); (61%uint63, 56%uint63); (37%uint63, 58%uint63); (50%uint63, 46%uint63); (4%uint63, 51%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 54%uint63); (55%uint63, 58%uint63); (33%uint63, 16%uint63); (33%uint63, 16%uint63); (37%uint63, 58%uint63); (4%uint63, 35%uint63); (33%uint63, 16%uint63); (61%uint63, 56%uint63); (9%uint63, 59%uint63); (12%uint63, 57%uint63); (24%uint63, 27%uint63); (4%uint63, 51%uint63); (31%uint63, 41%uint63); (49%uint63, 23%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (34%uint63, 24%uint63); (36%uint63, 25%uint63); (38%uint63, 26%uint63); (40%uint63, 27%uint63); (42%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 45%uint63); (19%uint63, 21%uint63); (2%uint63, 46%uint63); (2%uint63, 56%uint63); (2%uint63, 47%uint63); (2%uint63, 60%uint63); (2%uint63, 48%uint63); (2%uint63, 61%uint63); (2%uint63, 49%uint63); (2%uint63, 62%uint63); (2%uint63, 50%uint63); (2%uint63, 62%uint63); (2%uint63, 51%uint63); (2%uint63, 62%uint63); (2%uint63, 51%uint63); (33%uint63, 21%uint63); (35%uint63, 21%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63); (2%uint63, 53%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (52%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 31%uint63); (2%uint63, 55%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 55%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_049_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LE_1LC0RF_0LD1LE_1RA---_1RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD0RE_1RC0LF_0RD1RE_1LA---_1LE1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_01 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0RA_1LE0RB_0LA0LF_0LE0LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD0LA_1RE0LB_0RA0RF_0RE0RD_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1RE0LE_1LD1LF_1LB0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LA_1LE0RE_1RD1RF_1RB0RF_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1LF_1RF1LE_0LD0LF_1RA0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1RF_1LF1RE_0RD0RF_1LA0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1LE_0LB---_1RA0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1RE_0RB---_1LA0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0LE1LD_1LF0LA_1RA0RD_0RF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_0RB---_0RE1RD_1RF0RA_1LA0LD_0LF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RE_1RF1LE_0LD0LF_0RA0RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LE_1LF1RE_0RD0RF_0LA0LD_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_0LE0LB_1RA0LG_1RA---_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LF_0RE0RB_1LA0RG_1LA---_0LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1LB_0LE0LB_1RE0RF_1RA1LE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1RB_0RE0RB_1LE0LF_1LA1RE_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1RF1LE_0LD0LF_0RA0RD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1LA_1LF1RE_0RD0RF_0LA0LD_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RF1LE_0LD0LF_0RA0RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1LF_1LF1RE_0RD0RF_0LA0LD_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RA_1RF1LE_0LD0LF_0RA0RD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LA_1LF1RE_0RD0RF_0LA0LD_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RE_0RA0LE_0LA0LF_1LB0LE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LE_0LA0RE_0RA0RF_1RB0RE_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RA_1RF0LB_1LD0RD_0RA1RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LA_1LF0RB_1RD0LD_0LA1LD_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RG_0LB1LB_1RF0LC_1LD---_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LG_0RB1RB_1LF0RC_1RD---_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_15 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_0LE0RD_1LF0LD_1LB0RC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_0RE0LD_1RF0RD_1RB0LC_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_16 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0LC1RF_0LB---_1LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0RC1LF_0RB---_1RE0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_17 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0LC1RF_0LB---_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0RC1LF_0RB---_1RE1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_18 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RE_0LF0LC_0LD1RA_0RA1LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LE_0RF0RC_0RD1LA_0LA1RC_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_19 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RC1LB_1LC0LB_---0RA_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LF_0LC1RB_1RC0RB_---0LA_0RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_20 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_0RA0RE_1RD1LF_0LE0LD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_0LA0LE_1LD1RF_0RE0RD_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_21 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0LA_1LE0LF_1RA0LD_1LC1LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0RA_1RE0RF_1LA0RD_1RC1RE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_22 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RA_0RE0RB_1LF0LG_1LD0LF_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LA_0LE0LB_1RF0RG_1RD0RF_1RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_23 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RE_0LE0LA_1RA1LF_0LD1LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LE_0RE0RA_1LA1RF_0RD1RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_24 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1LB0LB_1LA1LB_0LA1RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LF_1RB0RB_1RA1RB_0RA1LA_---0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_25 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1LB0LB_1LA1LB_0LF1RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LF_1RB0RB_1RA1RB_0RF1LA_---0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_26 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1LE0RC_1LB0LD_0RB0RA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LF_1RE0LC_1RB0RD_0LB0LA_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_27 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LB1LA_0LD1LF_0LE0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RB1RA_0RD1RF_0RE0RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_28 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LE0RB_0LA0LF_1LE1LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RE0LB_0RA0RF_1RE1RB_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_29 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LE0RB_1RF0LF_0RD1LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RE0LB_1LF0RF_0LD1RB_1LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_30 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RB_0LE1RA_1RF0LC_1LB1LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD0LB_0RE1LA_1LF0RC_1RB1RD_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_31 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RF_1LE0LB_0LA1LD_1RG1LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LF_1RE0RB_0RA1RD_1LG1RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_32 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1RE_1LB0LC_0LE0RF_1RA---_0LD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1LE_1RB0RC_0RE0LF_1LA---_0RD0LB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_33 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LF_1LE0LG_0LF0LB_1RA1LE_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0RF_1RE0RG_0RF0RB_1LA1RE_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_34 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RF_1RE0LG_1LF0RE_0LA0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LF_1LE0RG_1RF0LE_0RA0RB_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_35 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1RB_1LE0LF_0LF0LB_1LB0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD1LB_1RE0RF_0RF0RB_1RB0LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_36 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1RB_1LE0LF_0LF0LB_1LB1LE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD1LB_1RE0RF_0RF0RB_1RB1RE_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_37 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1RB_1RE0LG_1LF0RE_0LA0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD1LB_1LE0RG_1RF0LE_0RA0RB_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_38 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_1RB0LE_1LD1LF_1LE0RA_1RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_1LB0RE_1RD1RF_1RE0LA_1LF0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_39 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_1RF0LE_1LD1LF_1LE0RA_1RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_1LF0RE_1RD1RF_1RE0LA_1LF0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_40 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_1LA0LE_1LG1RF_0LG---_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_1RA0RE_1RG1LF_0RG---_1LE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_41 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LC_1LE0LD_0RF0LC_---1LA_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RC_1RE0RD_0LF0RC_---1RA_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_42 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LC_1LE0LD_0RF0LC_---1LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RC_1RE0RD_0LF0RC_---1RG_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_43 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LC_1LE0LD_1RF0LC_---0RA_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RC_1RE0RD_1LF0RC_---0LA_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_44 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_1LE0LD_0LA0LF_0LB0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_1RE0RD_0RA0RF_0RB0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_45 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LC0RA_0LF0RE_1LC0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RE_1RC0LA_0RF0LE_1RC0RD_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_46 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LC0RA_0LF1LC_1LC0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RE_1RC0LA_0RF1RC_1RC0RD_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_47 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RB_1LE0LF_1RB0LD_1LD0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0LB_1RE0RF_1LB0RD_1RD0RC_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_48 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD0RA_1LB1LE_0LD1RF_---1LD_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_0RD0LA_1RB1RE_0RD1LF_---1RD_1RG0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_49 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD1LF_1LE0RD_1LC0RG_1RA0LF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_0RD1RF_1RE0LD_1RC0LG_1LA0RF_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_50 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1LA_0LE0LD_1RF1LC_0RA1RB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_1RD1RA_0RE0RD_1LF1RC_0LA1LB_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_51 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1LC_1LE0RE_0RF0LC_---1RA_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_1RD1RC_1RE0LE_0LF0RC_---1LA_1RA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_52 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0RB_1LE0RF_0LC0LF_1RA0LE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0LB_1RE0LF_0RC0RF_1LA0RE_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_53 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LE_1RG1LC_1RF1LA_---0LD_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1RE_1LG1RC_1LF1RA_---0RD_0LE0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_54 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RF_1LE0LF_1RA0LD_0LE1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LF_1RE0RF_1LA0RD_0RE1LG_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_55 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD1LE_0RF0LC_1LC0RE_1LA0RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD1RE_0LF0RC_1RC0LE_1RA0LA_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_56 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD1RF_1LE0RB_0LF0LE_1RA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD1LF_1RE0LB_0RF0RE_1LA0RD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_57 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB1LE_1RF0LC_1RA1LD_---0RE_0RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB1RE_1LF0RC_1LA1RD_---0LE_0LA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_58 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LF_1RE0LA_1LF0RA_0LC0LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD0RF_1LE0RA_1RF0LA_0RC0RE_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_59 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LE_0LF0LC_0LF0RA_1RA1LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0RE_0RF0RC_0RF0LA_1LA1RC_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_60 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RB_0LE0LF_0LF0LC_1RA1LD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD0LB_0RE0RF_0RF0RC_1LA1RD_1RD---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_61 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RF_0LE0LD_1LB0RB_1RA0RB_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LF_0RE0RD_1RB0LB_1LA0LB_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_62 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RE_1LC0LD_---0RF_1RG0RA_0RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB0LE_1RC0RD_---0LF_1LG0LA_0LB0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_63 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD---_1LE1LF_1RG0LD_0LB0RF_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD---_1RE1RF_1LG0RD_0RB0LF_1LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_64 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0RE_1LE0RB_0LF0LE_1RA0LD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0LE_1RE0LB_0RF0RE_1LA0RD_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_65 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD0LE_1LA0LE_1LC0RF_0RE---_0LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD0RE_1RA0RE_1RC0LF_0LE---_0RC1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_66 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD0LE_1LA0LE_1LC0RF_0RE---_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD0RE_1RA0RE_1RC0LF_0LE---_0RC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_67 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD0LE_1LA0LE_1LC0RF_0RE---_0LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD0RE_1RA0RE_1RC0LF_0LE---_0RG1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_68 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LA_1RB0RE_1RD1LF_0LE0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RA_1LB0LE_1LD1RF_0RE0RD_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_69 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_70 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_049_71 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_72 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_73 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_74 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_0RF0LC_0RB0RA_---1LA_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_0LF0RC_0LB0LA_---1RA_1RG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_75 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_1RB0LC_0RF0RA_1RC---_0LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_1LB0RC_0LF0LA_1LC---_0RG0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_76 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_1RF0LC_0RB0RA_---0LB_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_1LF0RC_0LB0LA_---0RB_1RG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_77 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_1RF0LC_0RB0RA_---1RA_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_1LF0RC_0LB0LA_---1LA_1RG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_78 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_1RF0LC_0RB0RA_---1RB_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_1LF0RC_0LB0LA_---1LB_1RG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_79 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RA_1RB0LE_0LC1LF_0LE0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LA_1LB0RE_0RC1RF_0RE0LA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_80 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LA_1RB0RE_1RD1LF_0LE0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RA_1LB0LE_1LD1RF_0RE0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_049_81 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RE_0RE0LC_0LF1LG_---1LC_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LE_0LE0RC_0RF1RG_---1RC_1LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_82 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RE_1LA1LE_1LD0RF_0RG0RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LE_1RA1RE_1RD0LF_0LG0LC_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_83 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RE_1LA1LE_1LD0RF_0RG0RC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LE_1RA1RE_1RD0LF_0LG0LC_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_84 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RA_0RA0LE_0LC0LF_1LE0LE_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LA_0LA0RE_0RC0RF_1RE0RE_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_85 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RF_0LA0LE_1LB1LD_1RA---_1RC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LF_0RA0RE_1RB1RD_1LA---_1LC1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_86 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RC_1LA0RE_1RF---_1LG0RB_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD0LC_1RA0LE_1LF---_1RG0LB_0RC0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_87 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RF_1LA1LD_1RA0RF_1RE0RD_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD0LF_1RA1RD_1LA0LF_1LE0LD_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_88 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1LB_1LA1LD_1RA0RF_1RE0RD_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD1RB_1RA1RD_1LA0LF_1LE0LD_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_89 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LF_1RA1LE_0LC0RB_1LE0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RF_1LA1RE_0RC0LB_1RE0LD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_90 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LF_1RA1LE_0LC0RB_1LE0RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RF_1LA1RE_0RC0LB_1RE0LD_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_91 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RB_1LA0LC_1RF0LF_---1RG_1RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LB_1RA0RC_1LF0RF_---1LG_1LC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_92 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RB_1LA0LC_1RF1RC_---1RG_1RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LB_1RA0RC_1LF1LC_---1LG_1LC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_049_93 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LE_1LB1LE_1LF0RB_1RA0LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1RE_1RB1RE_1RF0LB_1LA0RC_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_94 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RF_1LE0LD_0LA0LC_0LA1RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LF_1RE0RD_0RA0RC_0RA1LA_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_95 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RF_1LE0LD_0LA0LC_0LB1RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LF_1RE0RD_0RA0RC_0RB1LA_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_96 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1LE_1LG0LE_1LA0RA_0RB---_0LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1RE_1RG0RE_1RA0LA_0LB---_0RE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_97 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RB_1LE0RD_1LA1LE_1RA0LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0LB_1RE0LD_1RA1RE_1LA0RF_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_98 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_1RA1RE_1LF0RE_1RD1LG_1LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_1LA1LE_1RF0LE_1LD1RG_1RE0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_049_99 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RA1RD_1RC0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RA0LC_1LA1LD_1LC0RE_1LF1RE_0LG1RD_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
