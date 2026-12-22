(* Extra_FAR7_00.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 0) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_4 mir=False *)
Lemma nonhalt_000_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RF1LE_0RA0LC_0RD---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA0LE_0LF1LA_0RA0LB_0RC---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0LE0LC_0RB0LA_1RE1LG_0RF---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RE_0RE0LC_1LF1RB_0LA0LG_---0LD") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LB_1LA0RA_1LF0LD_1RG---_1LE1RD") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_05 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RB0RD_1LE0LG_0LF0RF_1RA1LD_0LB---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_06 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE0RD_0RB1LA_0LA0LF_0LD1LG_0RF---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA1RF_1RD0RD_0LD1LG_0LB0LG") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_08 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RA_0LG0LA_0LB1RE_0RC1LB_---0LD") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_---0LD_1LE0LD_0RA0LB_0RG1LB_1RE1LA") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_---0LD_1LE0LD_0RA0LB_0RG1LB_1RE1LE") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_11 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD0LC_0LE---_1RF1LF_0RA0LB_0RE1LB") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_12 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0LC_0RB1LE_1LF1RE_---1LG_0RF1LC") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0RB_1LA1LC_1LF0LA_1LG---_0RE1LE") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_14 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RC_0LE1LD_0RB1LF_0LG1RE_0LA0LD") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_15 : ~halts (TM_from_str "1RB1LD_1LC1LF_0LA0RD_1LB1RE_0LC0RC_0LG---_0LA1RF") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_16 : ~halts (TM_from_str "1RB1LD_1LC1LF_0LA0RD_1LB1RE_0LC0RC_0LG---_0RE1RF") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0LF_1LF1LE_0LD1LG_0LA0RA_0RE---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_---0LE_1LF1RC_0LA1LG_0RF0LB") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_19 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_0LA1LF_0RE1LA_0RC0LA") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_20 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD1LA_1LE1LG_0LF0LD_1LA0RD_0RD---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_21 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD0LF_0RC0RE_1LF0LG_0LA0RA_0LC---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_22 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RB_0RC1LA_1LF0LE_0LG0LC_1LB---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_23 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RD0LD_1LE1RC_1LA1LD_0LG---_0RF1LB") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_24 : ~halts (TM_from_str "1RB1LF_1LC1RF_---0LD_1LE0LD_0RA0LB_0RG1LB_1RE1LA") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_25 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RE_1LE0RF_0LB0LD_1RC0LA_0RA---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_26 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_0LE0LB_0LF1RB_1RG0LA_0RA---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_27 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RD0LB_0LF1RB_1RG0LA_0RA---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_28 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1LD_0LE0LB_0LF1RB_1RG0LA_0RA---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_29 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LA0LD_1RA1LD_0RB1RF_0LA0RF_---0LB") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_30 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RA1RD_1LE0LA_1LF0LD_1LC1LG_---1RF") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_31 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA1RG_---1LF_1LC0RA_0LF1LD") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_32 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD0LC_1RF0LE_---1LA_0RF1RG_1RA1LF") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_33 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD0LG_0RA1LF_1LD0RE_1LB1RD_0LA---") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_34 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD0LB_---1LE_1LC0RA_1RA1RG_0LE1LF") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=False *)
Lemma nonhalt_000_35 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1LB_1LE1LD_0LF0LD_0RG---_1RA0RE") c0.
Proof. apply (prove_far7_orig _ dfa_0 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=False *)
Lemma nonhalt_000_36 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RD0LB_1LB1RE_0RD1RD_0LG1LA_---1RF") c0.
Proof. apply (prove_far7_orig _ dfa_1 524288%N 8000000%N 2000000%N). native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_37 : ~halts (TM_from_str "1RB---_0LC1RC_1RA0RD_1LE1RD_1LF0LC_0LG0LE_1RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LC_1LA0LD_1RE1LD_1RF0RC_0RG0RE_1LD1LF") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_38 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LC_1RD1LG_0RE0LD_1LB0RF_1RD1RE_1LC1LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_39 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0LD_1LB0RF_1RD1RE_1LC1LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_40 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RF_1LE1RG_1RA0LE_1RC0RF_0LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LF_1RE1LG_1LA0RE_1LC0LF_0RD1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_41 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_1LE1RG_1RA0LE_1RC0RF_0LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LF_1RE1LG_1LA0RE_1LC0LF_0RD1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_42 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA1RC_1RF0LB_1RG0RF_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA1LC_1LF0RB_1LG0LF_1LD0LC") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_43 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1LA_1RF1LB_0LG0RG_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_0RB1RA_1LF1RB_0RG0LG_0LD0LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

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
Lemma nonhalt_000_47 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0RE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_48 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0RG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_49 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_50 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0LC") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_51 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0LE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_52 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF0LF") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_53 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF1RB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_54 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF1RC") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_55 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LD_0LF0LC_0RA0LG_1RF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RD_0RF0RC_0LA0RG_1LF1LE") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_56 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RF1LC_1RB0LC_0RA1RE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LF1RC_1LB0RC_0LA1LE_1RC1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_57 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RF1LC_1RB0LC_1RA1RE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LF1RC_1LB0RC_1LA1LE_1RC1LD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_58 : ~halts (TM_from_str "1RB0LA_0LB1RC_1RD1LB_0LE1LF_---1LA_0RG1RF_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RB1LC_1LD1RB_0RE1RF_---1RA_0LG1LF_1RD0LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_59 : ~halts (TM_from_str "1RB0LA_0LB1RC_1RD1LB_0LE1RF_---1LA_0RG1RF_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RB1LC_1LD1RB_0RE1LF_---1RA_0LG1LF_1RD0LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_60 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LE1LA_1RE1LB_0LF0RF_1RB0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LD_1RE1RA_1LE1RB_0RF0LF_1LB0LG_0LC---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_61 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA1RG_1RF0RG_1RD0RF_1RE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC---_0RD1LE_1RA1LG_1LF0LG_1LD0LF_1LE1RD") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_62 : ~halts (TM_from_str "1RB0LA_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_63 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RE1RF_1RA0RE_0RG---_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_0LE1LF_1LA0LE_0LG---_0RF0LA") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_64 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0LE_1RE1LA_1LA0RF_1RD1RG_1RF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC---_0RD0RE_1LE1RA_1RA0LF_1LD1LG_1LF1RF") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_65 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1LE_---1LA_0RF1RE_1LC0RA_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1RE_---1RA_0LF1LE_1RC0LA_1RF1RB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_66 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1LE_---1LA_0RF1RE_1LC0RA_1RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1RE_---1RA_0LF1LE_1RC0LA_1LC1RB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_67 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1RE_---1LA_0RF1RE_1LC0RA_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1LE_---1RA_0LF1LE_1RC0LA_1RF1RB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_68 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1RE_---1LA_0RF1RE_1LC0RA_1RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1LE_---1RA_0LF1LE_1RC0LA_1LC1RB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_69 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_70 : ~halts (TM_from_str "1RB0LB_1LC0RB_0RG1LD_0LE1RE_1LF1RF_1LA0RC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LB_0LG1RD_0RE1LE_1RF1LF_1RA0LC_---1LB") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_71 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LC1LD_1RB0RA_1RA1RF_1RE1RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RC1RD_1LB0LA_1LA1LF_1LE1LG_0RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_72 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RD1RA_0LB0RE_0RF1RG_0LE1LG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LD1LA_0RB0LE_0LF1LG_0RE1RG_0LC---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_73 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RD1RA_0LB0RE_0RF1RG_0LE1RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LD1LA_0RB0LE_0LF1LG_0RE1LA_0LC---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_74 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_0RA0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_0LA0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_75 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_0RB0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_0LB0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_76 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_0RC0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_0LC0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_77 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_0RD0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_0LD0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_78 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_0RF0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_0LF0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_79 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_1LD0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_1RD0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_80 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_1RA0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_1LA0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_81 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_1RB0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_1LB0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_82 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_1RD0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_1LD0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_83 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD1LC_1RE0LG_1RF0RF_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD1RC_1LE0RG_1LF0LF_---1LG_1RA0LG") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_84 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RF_---1LE_1RA0LE_0RG1LC_1LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1LF_---1RE_1LA0RE_0LG1RC_1RC1LC") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_85 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RE_---0LA_0RF0LC_1RB0LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LE_---0RA_0LF0RC_1LB0RG_1RF0RF") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_86 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RE_---0LA_0RF1LC_1RB0LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LE_---0RA_0LF1RC_1LB0RG_1RF0RF") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_000_87 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0LB_0RE0RG_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0RB_0LE0LG_1LF1LE_0RC0LD_1RF---") dfa_2 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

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
