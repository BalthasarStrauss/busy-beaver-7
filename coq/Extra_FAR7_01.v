(* Extra_FAR7_01.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 1) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_001_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1LA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LG1RD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RG1LD_1RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0RC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0LA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_0LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1RC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1LA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_19 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_20 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_21 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LC1RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RC1LD_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_1RG1RA_1LG1RD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_1LG1LA_1RG1LD_1RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_23 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LC_0RE0LD_1LE1RF_0RA1LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RC_0LE0RD_1RE1LF_0LA1RA_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_24 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LC_0RE0LD_1LE1RF_0RA1LC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RC_0LE0RD_1RE1LF_0LA1RC_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_25 : ~halts (TM_from_str "1RB0LD_0LC---_1LE1RD_0RC0RD_1LF0RA_0LG0LA_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC---_1RE1LD_0LC0LD_1RF0LA_0RG0RA_0RA0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_26 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0LF_1LE1RE_0LC0RF_0RG0LA_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC---_0LD0RF_1RE1LE_0RC0LF_0LG0RA_1LD0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_27 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_28 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE1LG_0RA---_0RD0LE_1LB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE1RG_0LA---_0LD0RE_1RB1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_29 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE1LG_0RA---_0RD1RB_1LB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE1RG_0LA---_0LD1LB_1RB1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_30 : ~halts (TM_from_str "1RB0LD_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_31 : ~halts (TM_from_str "1RB0LD_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_32 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0LE_1LA1LD_---0RF_1LB1RG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0RE_1RA1RD_---0LF_1RB1LG_1LF0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_33 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_0LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_34 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_35 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_36 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_37 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_38 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_39 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_40 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_41 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_42 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_43 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC1LG_1LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_44 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC0LG_0LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_45 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC0LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_46 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC0LG_1RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_47 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC1RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC1LG_0RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_48 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC1LG_1RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_49 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC1LG_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_50 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_51 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_52 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_53 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_54 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_55 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_56 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_57 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_58 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_59 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC1LG_1LB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_60 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RF_0LA1RG_1LA0RC_1RA1RB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD0LF_0RA1LG_1RA0LC_1LA1LB_0RD---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_61 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RF_0LA1RG_1LA0RC_1RA1RB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD0LF_0RA1LG_1RA0LC_1LA1LB_1LE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_62 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC0LA_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_63 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC0LE_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_64 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC1RE_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_65 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC1RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC1LA_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_66 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC1RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC1LE_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_67 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RF_1LA0LF_1LF1LD_0LA1LF_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0LF_1RA0RF_1RF1RD_0RA1RF_---1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_68 : ~halts (TM_from_str "1RB0LE_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_69 : ~halts (TM_from_str "1RB0LE_1LC0LD_0RD0LC_0LB1RE_1RF1RG_0RA0RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RD_0LD0RC_0RB1LE_1LF1LG_0LA0LE_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_70 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC0RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_71 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_72 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC0RG") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_73 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC1RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_74 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC1RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_75 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC1LC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_76 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LG_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1LE_1RF0LE_0LD0RG_1RC1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_77 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RF1RE_1LF0RE_0RG0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LF1LE_1RF0LE_0LG0RB_---1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_78 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RF1RE_1LF0RE_1RG0LB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LF1LE_1RF0LE_1LG0RB_---1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_79 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RG1RE_1LF0RE_0RD0LB_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LG1LE_1RF0LE_0LD0RB_---0RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_80 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RG1RE_1LF0RE_0RD0LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LG1LE_1RF0LE_0LD0RB_---0RE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_81 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RG1RE_1LF0RE_0RD0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LG1LE_1RF0LE_0LD0RB_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_82 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RG1RE_1LF0RE_0RD0LB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_0LG1LE_1RF0LE_0LD0RB_---0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_83 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RG1RE_1LF0RE_0RD0LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LG1LE_1RF0LE_0LD0RB_---0RC") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_84 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RG1RE_1LF0RE_0RD0LB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LG1LE_1RF0LE_0LD0RB_---0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_85 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RG1RE_1LF0RE_0RD0LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LG1LE_1RF0LE_0LD0RB_---0RF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_86 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB1RE_1RF1RG_0RA0RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LD0RC_0RB1LE_1LF1LG_0LA0LE_0RE---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_87 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD---_1LE1RF_1LF0LD_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD---_1RE1LF_1RF0RD_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_88 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD---_1LE1RF_1LF1RG_1LG0RF_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD---_1RE1LF_1RF1LG_1RG0LF_0RB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_89 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1LB_1LA1RD_1RF0LC_0RA1RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1RB_1RA1LD_1LF0RC_0LA1LG_0RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_90 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LC1LD_---1LE_1RF0LF_0RA1LA_0LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RC1RD_---1RE_1LF0RF_0LA1RA_0RB1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_91 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_0LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_0RD1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_92 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_0LG1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_0RG1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_93 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_0RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_0LC1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_94 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_0RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_0LE1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_95 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_1RC1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_96 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_1RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_1LC1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_97 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LD1LC_1RE1RD_1RA0LA_---1LG_1RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LB_0RD1RC_1LE1LD_1LA0RA_---1RG_1LD1RB") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_98 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RF_1LE0RA_0LG0LA_0RC0RF_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LF_1RE0LA_0RG0RA_0LC0LF_0RA0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_99 : ~halts (TM_from_str "1RB0LF_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
