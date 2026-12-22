(* FAR7_042.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 42/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (15%uint63, 3%uint63); (16%uint63, 4%uint63); (58%uint63, 5%uint63); (59%uint63, 51%uint63); (32%uint63, 25%uint63); (34%uint63, 27%uint63); (35%uint63, 28%uint63); (36%uint63, 31%uint63); (48%uint63, 45%uint63); (49%uint63, 46%uint63); (49%uint63, 46%uint63); (57%uint63, 17%uint63); (57%uint63, 19%uint63); (57%uint63, 20%uint63); (57%uint63, 21%uint63); (14%uint63, 18%uint63); (15%uint63, 6%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (14%uint63, 24%uint63); (15%uint63, 7%uint63); (15%uint63, 8%uint63); (15%uint63, 9%uint63); (58%uint63, 26%uint63); (59%uint63, 52%uint63); (58%uint63, 29%uint63); (58%uint63, 30%uint63); (59%uint63, 53%uint63); (59%uint63, 54%uint63); (58%uint63, 33%uint63); (57%uint63, 38%uint63); (59%uint63, 55%uint63); (57%uint63, 42%uint63); (57%uint63, 43%uint63); (57%uint63, 44%uint63); (15%uint63, 10%uint63); (14%uint63, 37%uint63); (15%uint63, 11%uint63); (15%uint63, 12%uint63); (15%uint63, 12%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (58%uint63, 47%uint63); (58%uint63, 47%uint63); (59%uint63, 55%uint63); (57%uint63, 50%uint63); (57%uint63, 50%uint63); (14%uint63, 41%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 60%uint63); (57%uint63, 17%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (59%uint63, 60%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (14%uint63, 24%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 13%uint63); (38%uint63, 3%uint63); (30%uint63, 14%uint63); (46%uint63, 5%uint63); (31%uint63, 17%uint63); (32%uint63, 21%uint63); (33%uint63, 22%uint63); (34%uint63, 24%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (15%uint63, 13%uint63); (16%uint63, 13%uint63); (50%uint63, 6%uint63); (51%uint63, 7%uint63); (18%uint63, 13%uint63); (51%uint63, 8%uint63); (51%uint63, 9%uint63); (51%uint63, 10%uint63); (19%uint63, 13%uint63); (20%uint63, 13%uint63); (51%uint63, 11%uint63); (23%uint63, 13%uint63); (51%uint63, 12%uint63); (51%uint63, 12%uint63); (25%uint63, 13%uint63); (26%uint63, 13%uint63); (26%uint63, 13%uint63); (46%uint63, 45%uint63); (46%uint63, 52%uint63); (46%uint63, 53%uint63); (46%uint63, 54%uint63); (46%uint63, 54%uint63); (46%uint63, 54%uint63); (46%uint63, 54%uint63); (46%uint63, 54%uint63); (39%uint63, 40%uint63); (61%uint63, 41%uint63); (62%uint63, 59%uint63); (63%uint63, 60%uint63); (63%uint63, 60%uint63); (63%uint63, 60%uint63); (63%uint63, 60%uint63); (31%uint63, 56%uint63); (47%uint63, 40%uint63); (61%uint63, 42%uint63); (61%uint63, 43%uint63); (61%uint63, 44%uint63); (48%uint63, 40%uint63); (49%uint63, 40%uint63); (31%uint63, 56%uint63); (31%uint63, 56%uint63); (31%uint63, 56%uint63); (63%uint63, 60%uint63); (18%uint63, 13%uint63); (51%uint63, 7%uint63); (51%uint63, 7%uint63); (57%uint63, 13%uint63); (58%uint63, 13%uint63); (61%uint63, 41%uint63); (46%uint63, 45%uint63); (46%uint63, 45%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_042_00 : ~halts (TM_from_str "1RB0RF_0RC1RC_0LD0RA_1LE0LC_0LF0RF_1RB1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LC_0RD0LA_1RE0RC_0RF0LF_1LB1LG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD---_0LE0RG_1LF1RE_1RA0LD_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD---_0RE0LG_1RF1LE_1LA0RD_0LE1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_02 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0LC_1LE1RG_1RA0LC_---0RA_0RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0RC_1RE1LG_1LA0RC_---0LA_0LB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1RD1RG_1LE0RA_1LC1LD_0LF1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LD_1LD1LG_1RE0LA_1RC1RD_0RF1RC_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_04 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RA_1LE0LD_1RB0LC_0RB1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LA_1RE0RD_1LB0RC_0LB1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_05 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RA_1LE0LD_1RB0LC_1RE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LA_1RE0RD_1LB0RC_1LE1LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_06 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_0LE1LA_1LC1RE_1RB1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RD_0RE1RA_1RC1LE_1LB1LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1LD_1LE1LC_1RF1LB_0RA1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1RD_1RE1RC_1LF1RB_0LA1LA_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1LD_1LE1LD_1RF1LB_0RA1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1RD_1RE1RD_1LF1RB_0LA1LA_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_09 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1LD_1LE1LE_1RF1LB_0RA1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1RD_1RE1RE_1LF1RB_0LA1LA_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_10 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1LD_0LC0LA_1RF1LC_0RG0RA_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE1RD_0RC0RA_1LF1RC_0LG0LA_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RG_1LF0LE_1RB1LD_1RB0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LG_1RF0RE_1LB1RD_1LB0LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_12 : ~halts (TM_from_str "1RB0RF_1LC---_0RD1LC_1LF1LE_1RA0LA_1RG0LD_1RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC---_0LD1RC_1RF1RE_1LA0RA_1LG0RD_1LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_13 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RE0LB_1LF0RA_1RG0LA_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_0LE0RB_1RF0LA_1LG0RA_0LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD0LC_1RE0LD_0LB1RD_1RG---_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD0RC_1LE0RD_0RB1LD_1LG---_1LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD0LC_1RE0LD_0LB1RD_1RG---_1RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD0RC_1LE0RD_0RB1LD_1LG---_1LA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_16 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1LE1LA_0RA1RD_---1RG_0RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1RE1RA_0LA1LD_---1LG_0LC1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE1LD_1RE1LB_1RA1LA_---0RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE1RD_1LE1RB_1LA1RA_---0LG_0LD1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_18 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE1LD_1LB1RA_1LG0RA_---0RC_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE1RD_1RB1LA_1RG0LA_---0LC_1RA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_19 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_0LF1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_0RF1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_20 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LD1RC_1RE1LB_1RA0RE_1RG1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1RD1LC_1LE1RB_1LA0LE_1LG1LE_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_21 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LD_1LE1LB_1LA1RG_---1RG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RD_1RE1RB_1RA1LG_---1LG_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RC1LB_0LE0RG_1LF1LC_1RD0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LC1RB_0RE0LG_1RF1RC_1LD0RF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_23 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD1LB_1LB0RE_1RA0RC_1RG1LA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD1RB_1RB0LE_1LA0LC_1LG1RA_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_24 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD1LB_1LB0RE_1RA0RC_1RG1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD1RB_1RB0LE_1LA0LC_1LG1LA_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_25 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF0LD_1LE0RA_1LB1LE_0RG0RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LF0RD_1RE0LA_1RB1RE_0LG0LD_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_26 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LG1LD_1LE0RA_1RA1LC_---1RD_0RB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RG1RD_1RE0LA_1LA1RC_---1LD_0LB1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_27 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RA_1RF0RC_0RE0LG_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RB_1LB0LA_1LF0LC_0LE0RG_---1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_28 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE0LD_1LB1LD_1RC0RA_1RG0LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE0RD_1RB1RD_1LC0LA_1LG0RC_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_29 : ~halts (TM_from_str "1RB0RF_1LC0LF_---0LD_1RE1LG_1RA0RD_0LD1LC_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_---0RD_1LE1RG_1LA0LD_0RD1RC_0RD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_30 : ~halts (TM_from_str "1RB0RF_1LC0LF_---0LD_1RE1LG_1RA0RD_0LD1LC_1RF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_---0RD_1LE1RG_1LA0LD_0RD1RC_1LF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_31 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RC1LE_0LD0LC_0LD0LG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LC1RE_0RD0RC_0RD0RG_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_32 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RC1LE_0LD0LC_0LD0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LC1RE_0RD0RC_0RD0LG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_33 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RC1LE_0LD0LC_0LD1LG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LC1RE_0RD0RC_0RD1RG_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_34 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RC1LE_0LD0LC_0LD1LG_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LC1RE_0RD0RC_0RD1RG_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_35 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RC1LE_1RF0LC_0LD1LG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LC1RE_1LF0RC_0RD1RG_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_36 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RD0LB_1RE0RC_0RA1RC_0LC0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LD0RB_1LE0LC_0LA1LC_0RC0LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_37 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0LD_1RE1LF_1RA0RD_0LD0RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE0RD_1LE1RF_1LA0LD_0RD0LG_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_38 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_0LD---_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_0RD---_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_39 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_0LD---_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_0RD---_0RB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_40 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_0LD0RG_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_0RD0LG_---1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_41 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_0LG---_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_0RG---_0LE1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_42 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_0LG---_1RC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_0RG---_1LC1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_43 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0RA0RE_0LC0LD_0RB---_1LE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RB_0LA0LE_0RC0RD_0LB---_1RE0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_44 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0RA0RE_0LC1RB_0RB---_1LE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RB_0LA0LE_0RC1LB_0LB---_1RE0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_45 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1RA1RE_1LD0LE_0RC---_1RG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RB_1LA1LE_1RD0RE_0LC---_1LG0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_46 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0RD_1RF1LE_0LD0LG_1RA0LB_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_---0LD_1LF1RE_0RD0RG_1LA0RB_1LA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_47 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE0LC_1LA1RG_1LD---_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE0RC_1RA1LG_1RD---_0RB0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_48 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE0LC_1LA1RG_1RG---_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE0RC_1RA1LG_1LG---_0RB0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_49 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE0RB_1LA1RD_1RG0LA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE0LB_1RA1LD_1LG0RA_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_50 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_1RE0LC_1RA1RF_0RE1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_1LE0RC_1LA1LF_0LE1LG_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_51 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0RD_---1LB_1LF1LE_1RG0LB_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0LD_---1RB_1RF1RE_1LG0RB_1LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_52 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_0LE1LB_0RC0RG_1RA1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_0RE1RB_0LC0LG_1LA1LE_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_53 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_0LE1LB_0RC0RG_1RA1RE_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_0RE1RB_0LC0LG_1LA1LE_1RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_54 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_0LE1LC_1RA1RG_1LD0RE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_0RE1RC_1LA1LG_1RD0LE_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_55 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1LE1RB_0LC0LB_1RG1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA1RD_1RE1LB_0RC0RB_1LG1RE_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_56 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1RE1LA_---0LF_0RD1LG_0LC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA1RD_1LE1RA_---0RF_0LD1RG_0RC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_57 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_0RG---_0RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RE1RC_0LC0RC_0LG---_0LD1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_58 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LB_1LE1LD_1LA0LB_1RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RB_1RE1RD_1RA0RB_1LG1LA_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_59 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LB_1RA0LE_1LD0LE_0RG---_0LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RB_1LA0RE_1RD0RE_0LG---_0RG1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_60 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_0RE0LC_1RA---_1RG0LA_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_0LE0RC_1LA---_1LG0RA_1RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_61 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_0RE0LC_1RA---_1RG0LG_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_0LE0RC_1LA---_1LG0RG_1RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_62 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_0RE0LC_1RA---_1RG1LA_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_0LE0RC_1LA---_1LG1RA_1RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_63 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_0RE0LC_1RA---_1RG1LG_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_0LE0RC_1LA---_1LG1RG_1RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_64 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_0RE0LC_1RF---_0RG1RF_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_0LE0RC_1LF---_0LG1LF_1LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_65 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1RB_1RE0LC_1LA---_0RG1RF_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1LB_1LE0RC_1RA---_0LG1LF_1LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_66 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RE0LD_0LE---_1LA0RA_1RC1RG_0LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_1LE0RD_0RE---_1RA0LA_1LC1LG_0RC1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_042_67 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RG1LD_1RE0LD_1RA0LE_---1RD_1LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LB_1LG1RD_1LE0RD_1LA0RE_---1LD_1RC1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_68 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LF0RD_---1RE_0RB0LE_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RF0LD_---1LE_0LB0RE_1LA1RG_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_69 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LF0RD_---1RE_0RB0LE_1RA1LG_0RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RF0LD_---1LE_0LB0RE_1LA1RG_0LE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_70 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LF0RD_---1RE_0RB0LF_1RA1LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RF0LD_---1LE_0LB0RF_1LA1RG_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_71 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LB0RD_1RF0LE_1LD1LA_---1RG_1RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RB0LD_1LF0RE_1RD1RA_---1LG_1LE0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_72 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LC0RD_1RF0LE_1LD1LA_---1RG_1RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RC0LD_1LF0RE_1RD1RA_---1LG_1LE0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_73 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD1RC_1RA1LE_0LC0LD_0RG1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD1LC_1LA1RE_0RC0RD_0LG1RE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_74 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA0LD_1RE0LC_1RF0RG_1RA0RF_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LD_0RA0RD_1LE0RC_1LF0LG_1LA0LF_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_042_75 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LC0LD_0LE0LB_1RF0RG_0RA0RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LD_0RC0RD_0RE0RB_1LF0LG_0LA0LE_0RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_76 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG1LA_0RE0LD_1RA---_0RG1LB_0LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LD_0RG1RA_0LE0RD_1LA---_0LG1RB_0RD0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_77 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1LC_1RE1LG_---0RA_0RG1RA_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD1RC_1LE1RG_---0LA_0LG1LA_0RA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_78 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_1RE0LG_0RA---_0RC0LC_0LB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD0RB_1LE0RG_0LA---_0LC0RC_0RB1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_79 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_1RE1LG_0RA---_0RC0LC_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD0RB_1LE1RG_0LA---_0LC0RC_1LF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_80 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LA0LA_1RA---_0RG1RC_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD0RC_1RA0RA_1LA---_0LG1LC_1LD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_81 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1RA0LG_---0RA_1LB1LD_1LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1LA0RG_---0LA_1RB1RD_1RD0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_82 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0RD_0RC0LE_1RC1RB_1RG0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0LD_0LC0RE_1LC1LB_1LG0RB_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_83 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0RD_0RC0LE_1RC1RC_1RG0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0LD_0LC0RE_1LC1LC_1LG0RB_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_84 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LB_---1RE_0LF1RA_1LB1RG_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD0RB_---1LE_0RF1LA_1RB1LG_0LA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_85 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_0LB1LG_1RG0RF_0RA---_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_0RB1RG_1LG0LF_0LA---_0RC1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_86 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE1LD_0LB0LA_0LC0RA_0RG0RE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE1RD_0RB0RA_0RC0LA_0LG0LE_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_87 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RG1LD_0RE0LF_1LC1RC_1LD1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LG1RD_0LE0RF_1RC1LC_1RD1RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_88 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RE1LD_0LB1LG_---1RA_1LD0RG_1RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LE1RD_0RB1RG_---1LA_1RD0LG_1LB1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_89 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RD0LC_1LE1RA_---0LB_1RG0LD_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LD0RC_1RE1LA_---0RB_1LG0RD_0LC0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_90 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA0LD_0RE0LB_1LF---_0LG0RD_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA0RD_0LE0RB_1RF---_0RG0LD_1LA0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_042_91 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LB_1LE0LB_1RA0LG_0RB---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RB_1RE0RB_1LA0RG_0LB---_1LE0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_92 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0RD_1LE1LB_1RA0RA_1RA0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0LD_1RE1RB_1LA0LA_1LA0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_93 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0RD_1LE1LB_1RA0RE_1RA0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0LD_1RE1RB_1LA0LE_1LA0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_94 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LC_1LE1LB_1RA0RA_1RA0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD1RC_1RE1RB_1LA0LA_1LA0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_95 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LC_1LE1LB_1RA0RE_1RA0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD1RC_1RE1RB_1LA0LE_1LA0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_96 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RD0LC_1LE0LF_1LB1LA_1RD1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LD0RC_1RE0RF_1RB1RA_1LD1LC_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_97 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_1LB0RA_1RD1RF_---0LC_0RB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE0RD_1RB0LA_1LD1LF_---0RC_0LB1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_042_98 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF1LD_0RE0LC_---0RD_1RA1LB_1RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF1RD_0LE0RC_---0LD_1LA1RB_1LE1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_042_99 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LG1LD_1RE1LC_---1RF_0LB1RA_1RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RG1RD_1LE1RC_---1LF_0RB1LA_1LD0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
