(* Extra_FAR7_02.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 2) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_002_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---1LB_0RG1RF_1LG0RF_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_---1RB_0LG1LF_1RG0LF_1LD0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_01 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_02 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD---_1LA1LD_0RA1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD---_1RA1RD_0LA1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_1LE1LD_0RA0LD_1RF0RE_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_1RE1RD_0LA0RD_1LF0LE_1RF1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA1RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA1RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE0LC_1LF0RE_0LA0LC_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE0RC_1RF0LE_0RA0RC_1LA1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_15 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_16 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_17 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_18 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA1RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_19 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA1RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_20 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1LE1RF_1LF0RE_0LA0LC_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LE_1RE1LF_1RF0LE_0RA0RC_1LA1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_21 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LD0LC_0RE1RF_1RA1RD_0LD1RB_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RE_1RD0RC_0LE1LF_1LA1LD_0RD1LB_---1RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_0RE1LE_0RF0LB_---1RG_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_0LE1RE_0LF0RB_---1LG_1RE0LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RE1RF_1RA1RD_0LD1RB_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LE1LF_1LA1LD_0RD1LB_---1RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_24 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_25 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_26 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_---0LE_1RB0LB_0RA0LC_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LF_---0RE_1LB0RB_0LA0RC_1RA0RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_27 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_---0LE_1RB0LB_0RA1LC_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LF_---0RE_1LB0RB_0LA1RC_1RA0RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_28 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RA1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_29 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RB1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_30 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RC1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_31 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RD1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_32 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RE1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_33 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RF1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_34 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0RG1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_35 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LA1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_36 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LB1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_37 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LC1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_38 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LD1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_39 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LE1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_40 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LF1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_41 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LG1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_42 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RA1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_43 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RB1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_44 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RC1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_45 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RD1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_46 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RE1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_47 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RF1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_48 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1RG1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_49 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LA1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_50 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LB1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_51 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LC1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_52 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LD1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_53 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LE1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_54 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LF1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_55 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_1RG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_1LG1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_56 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RG_1LE---_1LF0LF_1RA0LE_1LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LF_0RD0LG_1RE---_1RF0RF_1LA0RE_1RC0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_57 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RG_1LE---_1LF0LF_1RA0LE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LF_0RD0LG_1RE---_1RF0RF_1LA0RE_1RC1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_58 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LB_---0RE_0RF1RE_1LA0RC_1LF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD1RB_---0LE_0LF1LE_1RA0LC_1RF1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_59 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE1RC_1LF1LE_1LC0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE1LC_1RF1RE_1RC0LG_---1LB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_60 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE1RC_1LF1LE_1LC1RG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE1LC_1RF1RE_1RC1LG_---0RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_61 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE1RC_1LF1LE_1LC1RG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE1LC_1RF1RE_1RC1LG_---0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_62 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD0LC_0RE---_0LB1RF_1RA0RG_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LD0RC_0LE---_0RB1LF_1LA0LG_1LF1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_63 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1RE_0LA1LB_0RG1RF_1LA0LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1LE_0RA1RB_0LG1LF_1RA0RD_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_64 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1RE_0LD1LB_0RG1RF_1LA0LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1LE_0RD1RB_0LG1LF_1RA0RD_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_65 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LE_1LA1LF_0LC0RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RC_0RE1RE_1RA1RF_0RC0LG_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_66 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LE_1LA1LF_0LC0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RC_0RE1RE_1RA1RF_0RC0LG_---1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_67 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LE_1LA1LF_0LC1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RC_0RE1RE_1RA1RF_0RC1LG_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_68 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LE_1LA1LF_0LC1RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RC_0RE1RE_1RA1RF_0RC1LG_---1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_69 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RF_1RE---_1LF0RG_0LC1LE_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1LD1LF_1LE---_1RF0LG_0RC1RE_1LA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_70 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA0LG_0LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_71 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA0LG_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_72 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA0LG_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_73 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA1LG_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_74 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA1LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_75 : ~halts (TM_from_str "1RB0RB_1LB0LC_1RD1LC_1RA1RE_0RF0RA_0LE1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RB0RC_1LD1RC_1LA1LE_0LF0LA_0RE1LG_---1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_76 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_0LB1RE_1RF1LD_---0RG_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RE0RD_0RB1LE_1LF1RD_---0LG_1RC0LC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_77 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RF1LD_0RE0RB_1LF1RA_1RE1LG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC1RB_1LF1RD_0LE0LB_1RF1LA_1LE1RG_---1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_78 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RD0LC_1LE0RF_0LG1LC_1RA0RB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RC_1LD0RC_1RE0LF_0RG1RC_1LA0LB_---1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_79 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_0RE1RD_1LF0RE_0LG1LG_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_0LE1LD_1RF0LE_0RG1RG_0RA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_80 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RA_0RE1RD_1LF0RE_0LG1LG_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LA_0LE1LD_1RF0LE_0RG1RG_0RA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_81 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD1LC_1RA0LF_0RA1RE_1LF0LA_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD1RC_1LA0RF_0LA1LE_1RF0RA_---1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_82 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_83 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_84 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD1LB_1LA1RE_---0LC_1LD0RG_1RF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LD1RB_1RA1LE_---0RC_1RD0LG_1LF1LG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_85 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_86 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RC_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_87 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LD_1LC1RG_1RD0RF_1RA0RB_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LE1RD_1RC1LG_1LD0LF_1LA0LB_---0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_88 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LD_1LC1RG_1RD0RF_1RA0RB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LE1RD_1RC1LG_1LD0LF_1LA0LB_---0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_89 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_90 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LG0RD_0RA0LE_1RF0LB_0RG---_0RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LC_0RG0LD_0LA0RE_1LF0RB_0LG---_0LB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_91 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_92 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LA_0RF0LB_1RA0LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RA_0LF0RB_1LA0RG_1RF0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_93 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LA_0RF1LB_1RA0LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RA_0LF1RB_1LA0RG_1RF0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_94 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LF_---1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RF_---1LF_1RG0LF_0LE0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_95 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0LG1LB_1RF1RE_1LF0RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_0RG1RB_1LF1LE_1RF0LC_---1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_96 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RF1LD_1LE1RC_1LB1LC_0RA0RG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC0LE_1LF1RD_1RE1LC_1RB1RC_0LA0LG_---0LB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_97 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RD0LB_1RE1LC_1RA0RA_0RG0RC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_0RC1RB_0LD0RB_1LE1RC_1LA0LA_0LG0LC_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_98 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_99 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LC1LA_1RF1RE_1RD1RG_1RB0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LD_0RC1RA_1LF1LE_1LD1LG_1LB0RB_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
