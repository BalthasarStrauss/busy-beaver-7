(* Extra_FAR7_02.v — 9 machine-checked BB(7) NONHALT_FAR proofs (shard 2) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_002_37 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_1LC1RD_1RF1LE_---1RG_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_1RC1LD_1LF1RE_---1LG_0LC1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_56 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RG_1LE---_1LF0LF_1RA0LE_1LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LF_0RD0LG_1RE---_1RF0RF_1LA0RE_1RC0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_002_57 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RG_1LE---_1LF0LF_1RA0LE_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LF_0RD0LG_1RE---_1RF0RF_1LA0RE_1RC1LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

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
Lemma nonhalt_002_90 : ~halts (TM_from_str "1RB0RE_1LC1RC_0LG0RD_0RA0LE_1RF0LB_0RG---_0RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LC_0RG0LD_0LA0RE_1LF0RB_0LG---_0LB0RD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
