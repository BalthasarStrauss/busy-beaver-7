(* Extra_FAR7_01.v — 47 machine-checked BB(7) NONHALT_FAR proofs (shard 1) *)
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
Lemma nonhalt_001_26 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0LF_1LE1RE_0LC0RF_0RG0LA_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC---_0LD0RF_1RE1LE_0RC0LF_0LG0RA_1LD0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_34 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_37 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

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
Lemma nonhalt_001_48 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC1LG_1RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_49 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LE_1RA0RB_1RD0LF_1RC1LG_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_50 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1RB---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_53 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0LD_1RD1RA_1LC0LG_1LF---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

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
Lemma nonhalt_001_62 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC0LA_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_63 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC0LE_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_65 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC1RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC1LA_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_001_66 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RD_0RF1LA_0LC1RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LD_0LF1RA_0RC1LE_1LC---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
