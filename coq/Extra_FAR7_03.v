(* Extra_FAR7_03.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 3) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_003_00 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1LD_1RB0LD_1RF1LB_0LA0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RF1RD_1LB0RD_1LF1RB_0RA0LA_0LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_01 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RA_1LE0LD_0RF0RB_0LE0LA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD1LA_1RE0RD_0LF0LB_0RE0RA_0LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_02 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1LA_0LE1LC_1LF0LE_1LB0LC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1RA_0RE1RC_1RF0RE_1RB0RC_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_03 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1LA_0LE1LC_1LF0LE_1LB0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1RA_0RE1RC_1RF0RE_1RB0RC_---1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_04 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_05 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LA1LE_0RA1LF_0LC0RB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RA1RE_0LA1RF_0RC0LB_---0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_06 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_0LE0RF_1LC1LE_0LG1RF_0RF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_0RE0LF_1RC1RE_0RG1LF_0LF0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_07 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_0LE0RF_1LC1LE_0LG1RF_1LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_0RE0LF_1RC1RE_0RG1LF_1RD0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_08 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0LC_1LD1RE_0RF1LB_1RA0LB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0RC_1RD1LE_0LF1RB_1LA0RB_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_09 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0LC_1LD1RE_0RF1LF_1RA0LB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0RC_1RD1LE_0LF1RF_1LA0RB_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_10 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1RG_1RE0LD_0RF---_0LC1RA_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0LB_1RD1LG_1LE0RD_0LF---_0RC1LA_1LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_11 : ~halts (TM_from_str "1RB1LA_0LB1LC_1LD0LA_1LE0RD_1RF0LG_---1RD_0RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RB1RC_1RD0RA_1RE0LD_1LF0RG_---1LD_0LE1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_12 : ~halts (TM_from_str "1RB1LA_0LB1LC_1LD0LA_1LE0RD_1RF0LG_---1RD_1RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RB1RC_1RD0RA_1RE0LD_1LF0RG_---1LD_1LE1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0LB0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0RB0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0LE0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0RE0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_15 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0LG0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0RG0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_16 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0RB0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0LB0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_17 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0RC0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0LC0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_18 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_0RD0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_0LD0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_19 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_1LA0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_1RA0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_20 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_1LC0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_1RC0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_21 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_1LD0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_1RD0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_22 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE1RG_1LB1LD_1LF0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE1LG_1RB1RD_1RF0LB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_23 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RA_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_24 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RA_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_25 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RD_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_26 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RD_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_27 : ~halts (TM_from_str "1RB1LB_0LC1RA_1LF1RD_0RE0RG_1RC0LA_0RB0LF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC1LA_1RF1LD_0LE0LG_1LC0RA_0LB0RF_0LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_28 : ~halts (TM_from_str "1RB1LB_1RC1RA_1RD1LE_1LE0RB_1RF0LE_1RG---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC1LA_1LD1RE_1RE0LB_1LF0RE_1LG---_0RC0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_29 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RA_0LE1RF_1LB0LD_0RA---_0LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LA_0RE1LF_1RB0RD_0LA---_0RE0LB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_30 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1LA_1LE0LC_0RG1RF_0LD1LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD1RA_1RE0RC_0LG1LF_0RD1RF_---1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_31 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RA_1LB1LD_---1RF_0LG0RF_1RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LA_1RB1RD_---1LF_0RG0LF_1LD1LB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_32 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RA_1LB1LD_---1RF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LA_1RB1RD_---1LF_1RA0LG_1LF0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_33 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RA_1LB1LD_---1RF_1LG0RF_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LA_1RB1RD_---1LF_1RG0LF_0LE1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_34 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1LB1LD_---1RF_1LG0RF_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LG_1RB1RD_---1LF_1RG0LF_0LE1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_35 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RA_1LB1LD_---0LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1LA_1RB1RD_---0RF_1RA0LG_1LF0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_36 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RA_1LB1LD_---0LF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1LA_1RB1RD_---0RF_1LG0LF_1RA0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_37 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE---_0LA0LB_1RA1RG_1RF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LD0RC_1LE---_0RA0RB_1LA1LG_1LF1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_38 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0RD_1LD1LE_0LB1LG_0RB0RC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0LD_1RD1RE_0RB1RG_0LB0LC_---1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_39 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0LF_1RE1LD_0RF0RA_0LE0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0RF_1LE1RD_0LF0LA_0RE0LG_1LA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_40 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_41 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_42 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_1LA---_0RF0LA_0LE0LB_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_1RA---_0LF0RA_0RE0RB_1RC0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_43 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_1LA---_0RF0LA_0LE1LD_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_1RA---_0LF0RA_0RE1RD_1RC0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_44 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RC0LD_0LC0RE_1RF0RG_0RA1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LC0RD_0RC0LE_1LF0LG_0LA1LE_0RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_45 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RC0LD_0LC0RE_1RF1RG_0RA1RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LC0RD_0RC0LE_1LF1LG_0LA1LE_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_46 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RA_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_47 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RA0LB_0RF1RG_1RD1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD0RC_0LA0RB_0LF1LG_1LD1RA_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_48 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_49 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_50 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0RF_0LE1LD_0RA0LD_0RG0RE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0LF_0RE1RD_0LA0RD_0LG0LE_1LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_51 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD1RF_1RE1LD_0LA0RA_0RG---_0LF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD1LF_1LE1RD_0RA0LA_0LG---_0RF1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_52 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LA_1LB1RA_0RC0LC_0RG---_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RA_1RB1LA_0LC0RC_0LG---_0RE1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_53 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LA_1LB1RA_0RC0LC_0RG---_0RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RA_1RB1LA_0LC0RC_0LG---_0LD1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_54 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_55 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE1RD_0LB1LD_---1RC_1RG1LA_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE1LD_0RB1RD_---1LC_1LG1RA_0LA0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_56 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE1RD_0LB1LD_---1RC_1RG1RA_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE1LD_0RB1RD_---1LC_1LG1LA_0LA0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_57 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1RB1RD_0LA1RE_0LG0LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1LB1LD_0RA1LE_0RG0RB_---1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_58 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_1LE1LB_0RA0LE_1RG1LE_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LD_---0RD_1RE1RB_0LA0RE_1LG1RE_1LE0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_59 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_1LE1LB_0RA0LE_1RG1LF_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LD_---0RD_1RE1RB_0LA0RE_1LG1RF_1LE0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_60 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_61 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD1RG_0LG1RE_1RF1LE_0LA0RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD1LG_0RG1LE_1LF1RE_0RA0LA_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_62 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1LE_1RD0LC_0LA0RE_0LD1LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1RE_1LD0RC_0RA0LE_0RD1RB_---1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_63 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LE1RB_0RF0LB_---0RD_0RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_1RE1LB_0LF0RB_---0LD_0LE0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_64 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LE1RB_0RF0LB_---0RD_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_1RE1LB_0LF0RB_---0LD_0LE1LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_65 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_66 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_67 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE---_1LA0LF_1LG1RD_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE---_1RA0RF_1RG1LD_0RE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_68 : ~halts (TM_from_str "1RB1RA_1LB0RC_1LF1RD_1RE0RA_1RC0LE_0LG1LE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RB0LC_1RF1LD_1LE0LA_1LC0RE_0RG1RE_---1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_69 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_---1LE_1RC0LG_0RA1LC_1LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_---1RE_1LC0RG_0LA1RC_1RE0RG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_70 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RG_---1LE_0RF0LE_1LA1LB_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LG_---1RE_0LF0RE_1RA1RB_0LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_71 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RG_---1LE_1RF0LE_0LD1RG_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LG_---1RE_1LF0RE_0RD1LG_0LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_72 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RG_---1LE_1RF0LE_0LD1RG_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LG_---1RE_1LF0RE_0RD1LG_0LA1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_73 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB1RG_---0RE_1LF0LE_1RC0LE_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB1LG_---0LE_1RF0RE_1LC0RE_0LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_74 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB1RG_---0RE_1RC0LF_1LE0LF_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB1LG_---0LE_1LC0RF_1RE0RF_0LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_75 : ~halts (TM_from_str "1RB1RC_0RC0RB_1RD1LA_1LE0LC_0RG1RF_0LD1LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LB_1LD1RA_1RE0RC_0LG1LF_0RD1RF_---1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_76 : ~halts (TM_from_str "1RB1RC_1LB0RA_0RD0LC_1LE1RF_1LA1LG_0RB1RE_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RB0LA_0LD0RC_1RE1LF_1RA1RG_0LB1LE_---1RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_77 : ~halts (TM_from_str "1RB1RC_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_78 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_1LE1LA_1LF0RE_0RD0LE_1LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_1RE1RA_1RF0LE_0LD0RE_1RB0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_79 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1RG_0LA1LE_0RC0LE_1LC1RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA1LG_0RA1RE_0LC0RE_1RC1LF_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_80 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_81 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE0RG_0LC0LE_0RB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE0LG_0RC0RE_0LB0LD_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_82 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE0RG_0LC0LE_0RB0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE0LG_0RC0RE_0LB0LD_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_83 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE1RG_0LC0LE_0RB0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE1LG_0RC0RE_0LB0LD_0RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_84 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE1RG_0LC0LE_0RB0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE1LG_0RC0RE_0LB0LD_0LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_85 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LE1RG_0LC0LE_0RB0RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RE1LG_0RC0RE_0LB0LD_1LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_86 : ~halts (TM_from_str "1RB1RE_1RC1RG_0RD1LE_1LE0RA_1LF0LF_---0LA_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1LG_0LD1RE_1RE0LA_1RF0RF_---0RA_0RB0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_87 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RD_1RA1LE_0RB0LB_0RG---_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LD_1LA1RE_0LB0RB_0LG---_0RE1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_88 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RD_1RA1LE_0RB0LB_0RG---_0RC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LD_1LA1RE_0LB0RB_0LG---_0LC1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_89 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC0LD_1RA0LE_---1LF_0RG1LB_0LF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RC0RD_1LA0RE_---1RF_0LG1RB_0RF1LB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_90 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_91 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RB_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_92 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_93 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LC_1RE0LF_---0RA_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD1RC_1LE0RF_---0LA_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_94 : ~halts (TM_from_str "1RB1RF_1LC1LC_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RC_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_95 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_96 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_97 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LC_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_98 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD1LC_1RE0LF_---1RD_1LG0RF_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD1RC_1LE0RF_---1LD_1RG0LF_0LA0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_003_99 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD1LF_0LE0RA_1RF1RD_1LG0LG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1LD_0LD1RF_0RE0LA_1LF1LD_1RG0RG_---0RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
