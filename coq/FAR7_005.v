(* FAR7_005.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 5/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 16%uint63); (14%uint63, 7%uint63); (62%uint63, 3%uint63); (20%uint63, 8%uint63); (63%uint63, 5%uint63); (12%uint63, 34%uint63); (18%uint63, 34%uint63); (22%uint63, 25%uint63); (63%uint63, 9%uint63); (24%uint63, 28%uint63); (63%uint63, 11%uint63); (20%uint63, 15%uint63); (63%uint63, 13%uint63); (56%uint63, 34%uint63); (10%uint63, 16%uint63); (24%uint63, 40%uint63); (63%uint63, 17%uint63); (20%uint63, 39%uint63); (63%uint63, 19%uint63); (20%uint63, 41%uint63); (63%uint63, 21%uint63); (20%uint63, 42%uint63); (63%uint63, 23%uint63); (18%uint63, 34%uint63); (20%uint63, 51%uint63); (20%uint63, 52%uint63); (18%uint63, 34%uint63); (63%uint63, 26%uint63); (63%uint63, 27%uint63); (20%uint63, 52%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (10%uint63, 16%uint63); (14%uint63, 36%uint63); (60%uint63, 34%uint63); (14%uint63, 38%uint63); (61%uint63, 34%uint63); (56%uint63, 34%uint63); (18%uint63, 34%uint63); (56%uint63, 34%uint63); (56%uint63, 34%uint63); (61%uint63, 34%uint63); (61%uint63, 34%uint63); (61%uint63, 34%uint63); (14%uint63, 43%uint63); (61%uint63, 34%uint63); (14%uint63, 44%uint63); (14%uint63, 45%uint63); (14%uint63, 47%uint63); (56%uint63, 34%uint63); (56%uint63, 34%uint63); (61%uint63, 34%uint63); (14%uint63, 53%uint63); (14%uint63, 53%uint63); (63%uint63, 57%uint63); (24%uint63, 40%uint63); (29%uint63, 28%uint63); (30%uint63, 28%uint63); (63%uint63, 58%uint63); (63%uint63, 59%uint63); (62%uint63, 35%uint63); (62%uint63, 37%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (45%uint63, 24%uint63); (47%uint63, 25%uint63); (48%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 31%uint63); (2%uint63, 60%uint63); (19%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 32%uint63); (2%uint63, 62%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 41%uint63); (57%uint63, 21%uint63); (2%uint63, 41%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (36%uint63, 27%uint63); (38%uint63, 28%uint63); (40%uint63, 29%uint63); (40%uint63, 29%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (46%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 32%uint63); (2%uint63, 58%uint63); (48%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 39%uint63); (48%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (37%uint63, 21%uint63); (2%uint63, 59%uint63); (41%uint63, 21%uint63); (2%uint63, 59%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (51%uint63, 22%uint63); (52%uint63, 23%uint63); (53%uint63, 24%uint63); (60%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (44%uint63, 21%uint63); (4%uint63, 54%uint63); (48%uint63, 21%uint63); (4%uint63, 54%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (4%uint63, 45%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (40%uint63, 21%uint63); (4%uint63, 46%uint63); (4%uint63, 47%uint63); (4%uint63, 47%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (17%uint63, 21%uint63); (4%uint63, 37%uint63); (4%uint63, 39%uint63); (4%uint63, 41%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 33%uint63); (4%uint63, 43%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (41%uint63, 25%uint63); (43%uint63, 26%uint63); (45%uint63, 27%uint63); (47%uint63, 28%uint63); (49%uint63, 29%uint63); (49%uint63, 29%uint63); (55%uint63, 21%uint63); (2%uint63, 40%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 40%uint63); (58%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (19%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 30%uint63); (2%uint63, 63%uint63); (2%uint63, 32%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (31%uint63, 21%uint63); (35%uint63, 21%uint63); (35%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_005_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LE1RC_0RA0LD_1RG1LG_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RE1LC_0LA0RD_1LG1RG_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1RD0LE_0LF0RA_1LG1RC_0LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1LD0RE_0RF0LA_1RG1LC_0RD1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RF_0LF1LE_1LB1LD_1RA0LG_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LF_0RF1RE_1RB1RD_1LA0RG_0RC1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RF_0LF1LE_1LB1LD_1RA0LG_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LF_0RF1RE_1RB1RD_1LA0RG_0RC1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_04 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_1LE1RA_0LF1LC_1RB0LG_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RE_1RE1LA_0RF1RC_1LB0RG_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_05 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_1LE1RA_0LF1LC_1RB0LG_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RE_1RE1LA_0RF1RC_1LB0RG_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_06 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_1LE1RA_0LF1LC_1RB1LG_0LF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RE_1RE1LA_0RF1RC_1LB1RG_0RF0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_07 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RF_1LB0LE_1LD0RB_1RB1RA_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LF_1RB0RE_1RD0LB_1LB1LA_1LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1RB0LE_1LC1LF_0LD0LE_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1LB0RE_1RC1RF_0RD0RE_0LF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LG0LE_1RB0LF_0LD0RA_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RG0RE_1LB0RF_0RD0LA_1LE1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LG0LE_1RB0LF_0LD0RE_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RG0RE_1LB0RF_0RD0LE_1LE1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0LG1LE_1LB0RF_0LC1LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_0RG1RE_1RB0LF_0RC1RC_1LA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0LB0LE_1LB1LF_0LD0LD_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0RB0RE_1RB1RF_0RD0RD_1LB0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0LB0LE_1LB1LF_0LD0RE_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0RB0RE_1RB1RF_0RD0LE_1LB0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0LB0LE_1LB1LF_1RE0LD_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0RB0RE_1RB1RF_1LE0RD_1LB0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_005_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0RC0RE_1RD1LF_0LE0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0LC0LE_1LD1RF_0RE0RD_0RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_16 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1LE0LF_1RF0LD_0LC0RB_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1RE0RF_1LF0RD_0RC0LB_1RF1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RA_0RE1RA_1LF0LB_0LB0LG_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LA_0LE1LA_1RF0RB_0RB0RG_0RE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RC_0RE0LG_1LF0RB_0LB0RD_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LC_0LE0RG_1RF0LB_0RB0LD_0RE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_19 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_0LE0RF_1LF1LE_1RB0LD_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_0RE0LF_1RF1RE_1LB0RD_0LA1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_20 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_1LE1RA_0LB0LF_1LC1LE_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_1RE1LA_0RB0RF_1RC1RE_1LD1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_21 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RD_1RF0LE_0LC1LC_0LG1RG_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LD_1LF0RE_0RC1RC_0RG1LG_0LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_22 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RE_1LE0LC_1RF0LD_0LF0RG_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LE_1RE0RC_1LF0RD_0RF0LG_0LB0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RE_1LE0RE_1RA0LF_0LG1RD_1LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LE_1RE0LE_1LA0RF_0RG1LD_1RC0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_24 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LF_1RE0RA_1LF0RB_0LB1LG_0LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RF_1LE0LA_1RF0LB_0RB1RG_0RE0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_25 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RD_1RF0LE_0LC0LD_0RG1RA_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LD_1LF0RE_0RC0RD_0LG1LA_0LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_26 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RD_1RF0LE_0LC1LC_0LG1RG_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LD_1LF0RE_0RC1RC_0RG1LG_1LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_27 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LF_0RE1RC_1RF0LG_1LE0RA_1LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RF_0LE1LC_1LF0RG_1RE0LA_1RC1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_28 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LC0LB_0RF0LA_1LF0LG_0RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_0RC0RB_0LF0RA_1RF0RG_0LB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_29 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LC0LB_0RF0LA_1LF0LG_0RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_0RC0RB_0LF0RA_1RF0RG_0LB1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_30 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_1LC0LB_0LG0RF_0RG1RE_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_1RC0RB_0RG0LF_0LG1LE_1RA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_31 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1RF0LE_0LC0LD_0RG1RA_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_1LF0RE_0RC0RD_0LG1LA_0LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_32 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1RE0LD_0LF0RE_1LB1LD_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1LE0RD_0RF0LE_1RB1RD_0LC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_33 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RB_1LB1RA_0LF1RF_1LC0LG_0RG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LB_1RB1LA_0RF1LF_1RC0RG_0LG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_34 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RB_1LB1RA_0LF1RF_1LC0LG_0RG1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LB_1RB1LA_0RF1LF_1RC0RG_0LG1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_35 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RB_1LB1RA_0RE0RF_1RD0LG_1LF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LB_1RB1LA_0LE0LF_1LD0RG_1RF1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_36 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RA_0LB0RF_1LD0LE_1RG0RC_0RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LA_0RB0LF_1RD0RE_1LG0LC_0LE0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_37 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RB_1LC1RE_1RD0RA_0LB0LG_0LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LB_1RC1LE_1LD0LA_0RB0RG_0RB0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_38 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RB_1RE0LA_1LB0RG_0LB0LC_0LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LB_1LE0RA_1RB0LG_0RB0RC_0RF1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_39 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RB_1RE0RG_1LB0LB_0LB0LC_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LB_1LE0LG_1RB0RB_0RB0RC_0RG1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_40 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RB_1RE1RG_1LB0LB_0LB0LC_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LB_1LE1LG_1RB0RB_0RB0RC_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_41 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE0RG_0LF0LE_1RA0LD_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE0LG_0RF0RE_1LA0RD_1LC1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_42 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0LE0LD_1LB1LG_0LG0RF_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_0RE0RD_1RB1RG_0RG0LF_1LC0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_43 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0LF_1RE0LD_0LB0LF_0LC0RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0RF_1LE0RD_0RB0RF_0RC0LG_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_44 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0LF_1RE0LD_0LB1RF_0LC0RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0RF_1LE0RD_0RB1LF_0RC0LG_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_45 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_0RG0LE_1RD0LF_0LB0RD_1RF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LG_0LG0RE_1LD0RF_0RB0LD_1LF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_46 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RB_1LE1RA_1LG1LF_0RF0RG_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LB_1RE1LA_1RG1RF_0LF0LG_1LD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_47 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RE_0LE0RF_1LF0RA_1RD0LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RG_0LD1LE_0RE0LF_1RF0LA_1LD0RG_0RF0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_48 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RB_1LE1RA_1LC0LF_0RF0RG_0LE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LB_1RE1LA_1RC0RF_0LF0LG_0RE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_49 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RA_0RE0RD_1LF0RC_0LC0LB_0LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LA_0LE0LD_1RF0LC_0RC0RB_0RE0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_50 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RF_1RB0RE_1LC0RA_0LG0LF_1LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LF_1LB0LE_1RC0LA_0RG0RF_1RD1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_005_51 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RF_1RB0RE_1LC0RD_0LG0LF_1LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LF_1LB0LE_1RC0LD_0RG0RF_1RD1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_52 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RG_0RB0LE_1LD1LF_0LG1LG_1LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LG_0LB0RE_1RD1RF_0RG1RG_1RC0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_53 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LD_1LC1LE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RD_1RC1RE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_54 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LD_1LE1LE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RD_1RE1RE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_55 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LD_1LE1RE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RD_1RE1LE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_56 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LE_1LD1RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RE_1RD1LE_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_57 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LC1LE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RC1RE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_58 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LD1RE_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RD1LE_0LB0LF_1LE1RG_0RF0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_59 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0LA_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0RA_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_60 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0LB_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0RB_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_61 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0LC_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0RC_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_62 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0LD_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0RD_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_63 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0RA_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0LA_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_64 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0RB_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0LB_0RF0RG_1LG1RE_0LB0LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_65 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0RF_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0LF_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_66 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE0RG_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE0LG_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_67 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LA_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RA_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_68 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LB_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RB_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_69 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LD_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RD_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_70 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_71 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LF_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RF_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_72 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1LG_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1RG_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_73 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1RA_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1LA_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_74 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1RD_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1LD_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_75 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1RE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1LE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_76 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1RF_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1LF_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_005_77 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_1LE1RG_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_1RE1LG_0RF0RG_1LG1RE_0LB0LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_78 : ~halts (TM_from_str "1RB---_1RC1RA_0RD1LG_1LE1RF_0LF0RA_1RC0LC_0LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_0LD1RG_1RE1LF_0RF0LA_1LC0RC_0RE0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_79 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LE_1LC1RD_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RE_1RC1LD_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_80 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LF_1LE1RD_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RF_1RE1LD_0LB0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_81 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LG_1RB0RE_1RD1LF_0LE0LD_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RG_1LB0LE_1LD1RF_0RE0RD_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_82 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LG_1RB0RE_1RD1LF_0LE0LD_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RG_1LB0LE_1LD1RF_0RE0RD_0RC0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_005_83 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_0LF0LE_1LG0LC_0RA1LE_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_0RF0RE_1RG0RC_0LA1RE_1LD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_84 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LC1LE_0LG0LF_0RB0RG_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RC1RE_0RG0RF_0LB0LG_1LF1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_85 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LC1LE_1RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RC1RE_1LB0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_86 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LC1RE_0LF0LG_1RG1LE_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RC1LE_0RF0RG_1LG1RE_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_87 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LD1LE_0LG0LF_0RB0RG_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RD1RE_0RG0RF_0LB0LG_1LF1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_88 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1LF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1RF_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_89 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1LG_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1RG_0LB0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_90 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1LG_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1RG_1LG1RF_0RE0RG_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_91 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1RF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1LF_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_92 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1RG_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1LG_0LB0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_93 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC0LB_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC0RB_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_94 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC0LE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC0RE_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_95 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC0RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC0LE_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_96 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC0RF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC0LF_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_97 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC0RG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC0LG_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_98 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LC_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RC_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_005_99 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LC_1RG1LF_0RD0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RC_1LG1RF_0LD0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
