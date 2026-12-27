(* Extra_FAR7_00.v — 19 machine-checked BB(7) NONHALT_FAR proofs (shard 0) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_000_38 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LC_1RD1LG_0RE0LD_1LB0RF_1RD1RE_1LC1LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_39 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0LD_1LB0RF_1RD1RE_1LC1LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_44 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0RD_1RF0LG_0RC0LD_1LD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0LD_1LF0RG_0LC0RD_1RD1RE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_45 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0RD_1RF0LG_0RC0RC_1LD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0LD_1LF0RG_0LC0LC_1RD1RE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_46 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0RD_1RF0LG_0RC0RG_1LD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0LD_1LF0RG_0LC0LG_1RD1RE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_56 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RF1LC_1RB0LC_0RA1RE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LF1RC_1LB0RC_0LA1LE_1RC1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_57 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RF1LC_1RB0LC_1RA1RE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LF1RC_1LB0RC_1LA1LE_1RC1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_88 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0RA---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_89 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0RB---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_90 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0RC---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_91 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0RE---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_92 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_93 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0LA---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_94 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0LC---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_95 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_0LF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_96 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1RA---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_97 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1RB---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_98 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1RD---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_99 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_0RG1RA_1LC1RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_0LG1LA_1RC1LD_1RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
