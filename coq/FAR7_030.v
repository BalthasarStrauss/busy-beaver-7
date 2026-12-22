(* FAR7_030.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 30/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (17%uint63, 3%uint63); (36%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 10%uint63); (33%uint63, 11%uint63); (35%uint63, 12%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (36%uint63, 22%uint63); (56%uint63, 13%uint63); (60%uint63, 14%uint63); (36%uint63, 15%uint63); (36%uint63, 16%uint63); (36%uint63, 18%uint63); (36%uint63, 19%uint63); (8%uint63, 23%uint63); (36%uint63, 30%uint63); (36%uint63, 31%uint63); (49%uint63, 24%uint63); (50%uint63, 25%uint63); (36%uint63, 44%uint63); (35%uint63, 45%uint63); (60%uint63, 26%uint63); (60%uint63, 27%uint63); (36%uint63, 28%uint63); (36%uint63, 29%uint63); (36%uint63, 32%uint63); (36%uint63, 34%uint63); (36%uint63, 52%uint63); (36%uint63, 53%uint63); (36%uint63, 40%uint63); (8%uint63, 20%uint63); (36%uint63, 41%uint63); (8%uint63, 21%uint63); (8%uint63, 37%uint63); (35%uint63, 48%uint63); (50%uint63, 42%uint63); (50%uint63, 43%uint63); (36%uint63, 53%uint63); (36%uint63, 53%uint63); (60%uint63, 46%uint63); (60%uint63, 47%uint63); (36%uint63, 44%uint63); (60%uint63, 14%uint63); (36%uint63, 51%uint63); (36%uint63, 54%uint63); (60%uint63, 14%uint63); (8%uint63, 38%uint63); (8%uint63, 39%uint63); (36%uint63, 34%uint63); (36%uint63, 44%uint63); (36%uint63, 44%uint63); (36%uint63, 34%uint63); (36%uint63, 19%uint63); (8%uint63, 23%uint63); (50%uint63, 61%uint63); (50%uint63, 62%uint63); (50%uint63, 25%uint63); (8%uint63, 23%uint63); (60%uint63, 47%uint63); (60%uint63, 47%uint63); (36%uint63, 19%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (28%uint63, 4%uint63); (53%uint63, 5%uint63); (53%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (29%uint63, 12%uint63); (30%uint63, 13%uint63); (53%uint63, 25%uint63); (6%uint63, 18%uint63); (38%uint63, 14%uint63); (39%uint63, 15%uint63); (60%uint63, 16%uint63); (62%uint63, 17%uint63); (53%uint63, 19%uint63); (53%uint63, 20%uint63); (30%uint63, 51%uint63); (53%uint63, 31%uint63); (53%uint63, 32%uint63); (47%uint63, 23%uint63); (48%uint63, 24%uint63); (39%uint63, 26%uint63); (39%uint63, 27%uint63); (53%uint63, 46%uint63); (62%uint63, 33%uint63); (62%uint63, 34%uint63); (6%uint63, 35%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (53%uint63, 54%uint63); (53%uint63, 55%uint63); (53%uint63, 36%uint63); (53%uint63, 37%uint63); (30%uint63, 52%uint63); (53%uint63, 42%uint63); (53%uint63, 43%uint63); (6%uint63, 18%uint63); (6%uint63, 18%uint63); (48%uint63, 44%uint63); (48%uint63, 45%uint63); (53%uint63, 55%uint63); (53%uint63, 55%uint63); (39%uint63, 49%uint63); (39%uint63, 50%uint63); (53%uint63, 46%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (39%uint63, 15%uint63); (39%uint63, 15%uint63); (6%uint63, 35%uint63); (53%uint63, 46%uint63); (53%uint63, 46%uint63); (48%uint63, 45%uint63); (48%uint63, 45%uint63); (62%uint63, 34%uint63); (39%uint63, 58%uint63); (6%uint63, 35%uint63); (39%uint63, 58%uint63); (6%uint63, 35%uint63); (53%uint63, 37%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 4%uint63); (29%uint63, 45%uint63); (10%uint63, 5%uint63); (30%uint63, 46%uint63); (32%uint63, 47%uint63); (12%uint63, 8%uint63); (13%uint63, 9%uint63); (34%uint63, 48%uint63); (36%uint63, 49%uint63); (10%uint63, 31%uint63); (17%uint63, 14%uint63); (10%uint63, 33%uint63); (10%uint63, 35%uint63); (38%uint63, 50%uint63); (21%uint63, 18%uint63); (22%uint63, 19%uint63); (10%uint63, 37%uint63); (41%uint63, 51%uint63); (42%uint63, 52%uint63); (26%uint63, 23%uint63); (10%uint63, 39%uint63); (10%uint63, 40%uint63); (44%uint63, 53%uint63); (28%uint63, 27%uint63); (28%uint63, 27%uint63); (10%uint63, 43%uint63); (44%uint63, 53%uint63); (10%uint63, 43%uint63); (6%uint63, 4%uint63); (7%uint63, 4%uint63); (32%uint63, 47%uint63); (11%uint63, 4%uint63); (32%uint63, 47%uint63); (15%uint63, 4%uint63); (32%uint63, 47%uint63); (16%uint63, 4%uint63); (32%uint63, 47%uint63); (20%uint63, 4%uint63); (32%uint63, 47%uint63); (32%uint63, 47%uint63); (24%uint63, 4%uint63); (25%uint63, 4%uint63); (32%uint63, 47%uint63); (25%uint63, 4%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (29%uint63, 55%uint63); (29%uint63, 56%uint63); (29%uint63, 58%uint63); (13%uint63, 9%uint63); (29%uint63, 59%uint63); (29%uint63, 61%uint63); (13%uint63, 9%uint63); (29%uint63, 62%uint63); (29%uint63, 63%uint63); (29%uint63, 63%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 4%uint63); (29%uint63, 45%uint63); (21%uint63, 5%uint63); (30%uint63, 46%uint63); (32%uint63, 47%uint63); (22%uint63, 8%uint63); (23%uint63, 9%uint63); (35%uint63, 48%uint63); (36%uint63, 49%uint63); (24%uint63, 13%uint63); (25%uint63, 14%uint63); (26%uint63, 15%uint63); (38%uint63, 50%uint63); (41%uint63, 51%uint63); (42%uint63, 52%uint63); (27%uint63, 17%uint63); (44%uint63, 53%uint63); (28%uint63, 20%uint63); (28%uint63, 20%uint63); (44%uint63, 53%uint63); (21%uint63, 31%uint63); (21%uint63, 33%uint63); (21%uint63, 34%uint63); (21%uint63, 37%uint63); (21%uint63, 39%uint63); (21%uint63, 40%uint63); (21%uint63, 43%uint63); (21%uint63, 43%uint63); (6%uint63, 4%uint63); (7%uint63, 4%uint63); (32%uint63, 47%uint63); (10%uint63, 4%uint63); (32%uint63, 47%uint63); (32%uint63, 47%uint63); (11%uint63, 4%uint63); (12%uint63, 4%uint63); (32%uint63, 47%uint63); (16%uint63, 4%uint63); (32%uint63, 47%uint63); (32%uint63, 47%uint63); (18%uint63, 4%uint63); (19%uint63, 4%uint63); (32%uint63, 47%uint63); (19%uint63, 4%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (23%uint63, 9%uint63); (23%uint63, 9%uint63); (23%uint63, 9%uint63); (23%uint63, 9%uint63); (23%uint63, 9%uint63); (23%uint63, 9%uint63); (29%uint63, 61%uint63); (29%uint63, 62%uint63); (29%uint63, 63%uint63); (29%uint63, 63%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_030_00 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA1LD_1LE1LB_0RF1LG_---1RA_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA1RD_1RE1RB_0LF1RG_---1LA_1LC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_01 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1RD_1RE0LD_1LF0RF_0RB0LG_1LD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LG_---1LD_1LE0RD_1RF0LF_0LB0RG_1RD1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_02 : ~halts (TM_from_str "1RB0RA_0RC---_0RD0LA_1RE0LD_1LF1RG_1LG0LF_1LD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC---_0LD0RA_1LE0RD_1RF1LG_1RG0RF_1RD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_03 : ~halts (TM_from_str "1RB0RA_0RC---_0RD1RG_1RE0LA_1LF0RB_1LC0LE_0LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC---_0LD1LG_1LE0RA_1RF0LB_1RC0RE_0RD0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_04 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LE_0RE1RC_1RF0LF_0LG0LA_1LE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC---_1LD1RE_0LE1LC_1LF0RF_0RG0RA_1RE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_05 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RB_0RE1RC_1RF0LF_0LG0LA_1LE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LB_0LE1LC_1LF0RF_0RG0RA_1RE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_06 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RB_0RE1RC_1RF0LG_1LE1RF_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LB_0LE1LC_1LF0RG_1RE1LF_0RF0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_1RD1RA_0LE0LG_1RE1RF_1LB---_0LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0RD_1LD1LA_0RE0RG_1LE1LF_1RB---_0RB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0LG_1RE0LG_---1RF_0RG1RD_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0RG_1LE0RG_---1LF_0LG1LD_1RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RF_0LA0RB_1LE1LC_---1RG_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0LF_0RA0LB_1RE1RC_---1LG_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_10 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_0LE0RB_1RA0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_0RE0LB_1LA0LF_0RC1LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_11 : ~halts (TM_from_str "1RB0RA_0RC0RE_0LD---_1LE0LB_1LG1LF_0RD1LA_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LE_0RD---_1RE0RB_1RG1RF_0LD1RA_1LA1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_12 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1RF_1LE0LC_1RA0LD_0LA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1LF_1RE0RC_1LA0RD_0RA0LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_13 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1RG_0LE0LF_1LA1LF_0LD0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1LG_0RE0RF_1RA1RF_0RD0LD_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1RD_1LE---_0LF0LB_1RG0LE_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1LD_1RE---_0RF0RB_1LG0RE_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_15 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LC1RD_1RA0RE_---1LF_1LG0LA_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RC1LD_1LA0LE_---1RF_1RG0RA_1RD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_16 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LG_1RE0LG_---1RF_0RG1RD_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RG_1LE0RG_---1LF_0LG1LD_1RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_17 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LG_1RE0LG_---1RF_1LB1RD_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RG_1LE0RG_---1LF_1RB1LD_1RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_18 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RC_0LE0RD_0LF0LC_1LG---_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1LC_0RE0LD_0RF0RC_1RG---_1LA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_19 : ~halts (TM_from_str "1RB0RA_0RC1LB_1LD0RE_1LE0LB_1RG0LF_1LC1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1RB_1RD0LE_1RE0RB_1LG0RF_1RC1RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_20 : ~halts (TM_from_str "1RB0RA_0RC1LC_0RD0RA_1RE0LF_1LD1RG_0LE0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1RC_0LD0LA_1LE0RF_1RD1LG_0RE0RB_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_030_21 : ~halts (TM_from_str "1RB0RA_0RC1RC_1RD0LE_1LE0RF_1RB0LF_1RA1RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LC_1LD0RE_1RE0LF_1LB0RF_1LA1LG_0RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_22 : ~halts (TM_from_str "1RB0RA_0RC1RC_1RD0RG_1LE0LB_1RA1LF_1LD0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LC_1LD0LG_1RE0RB_1LA1RF_1RD0RE_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_030_23 : ~halts (TM_from_str "1RB0RA_0RC1RC_1RD1RG_1LE0RF_1RB0LF_1RA0LE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LC_1LD1LG_1RE0LF_1LB0RF_1LA0RE_0RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_24 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD0LC_1LE1LA_0RF0LC_1LF1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD0RC_1RE1RA_0LF0RC_1RF1LG_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_25 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1LF_1LE0RE_1RA0LC_1RG1LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD1RF_1RE0LE_1LA0RC_1LG1RC_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_26 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD1RD_1LE1RG_0LF0RF_1RA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD1LD_1RE1LG_0RF0LF_1LA0RD_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_27 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD1RD_1LE1RG_0LF0RF_1RA0LD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD1LD_1RE1LG_0RF0LF_1LA0RD_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_28 : ~halts (TM_from_str "1RB0RA_0RC1RE_1RD1LF_0LB1RC_0RF---_1RG0LG_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LE_1LD1RF_0RB1LC_0LF---_1LG0RG_1RD0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_29 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LC0LD_0LE1LD_1RF0LE_1RA---_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RC0RD_0RE1RD_1LF0RE_1LA---_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_30 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RA0RD_1LF1LE_1LD0RG_0LC1LB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RB_1LA0LD_1RF1RE_1RD0LG_0RC1RB_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_31 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RA1LD_1LE1RF_0LC1LC_---0RG_1RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RB_1LA1RD_1RE1LF_0RC1RC_---0LG_1LD0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_32 : ~halts (TM_from_str "1RB0RA_1LC0LC_0RD0LB_0LE1RC_1RF---_0RG0RA_1LE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_0LD0RB_0RE1LC_1LF---_0LG0LA_1RE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_33 : ~halts (TM_from_str "1RB0RA_1LC0LC_0RD1LB_0LB1RE_1RG1RF_1LD0RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_0LD1RB_0RB1LE_1LG1LF_1RD0LA_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_34 : ~halts (TM_from_str "1RB0RA_1LC0LC_0RD1LB_0LB1RE_1RG1RF_1RF0RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_0LD1RB_0RB1LE_1LG1LF_1LF0LA_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_35 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RE0LE_0RG0RF_1RG---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD0RB_0LE0RE_0LG0LF_1LG---_1LA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_36 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_0RF1LE_0LA1RE_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD1RB_0LF1RE_0RA1LE_---0LG_1RC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_37 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_0RF1RE_0LA1RE_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD1RB_0LF1LE_0RA1LE_---0LG_1RC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_38 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_1LA1RE_---1RF_0RB0LG_1LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD1RB_1RA1LE_---1LF_0LB0RG_1RD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_39 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RF1LD_0LE0RG_0LC1LE_0RB1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RC_1LF1RD_0RE0LG_0RC1RE_0LB1LA_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_40 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RF0LD_1RE1LG_0RC---_1RA1RE_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LF0RD_1LE1RG_0LC---_1LA1LE_0RB1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_41 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RF1LA_0LF0LE_1LB1RG_1RC0RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LF1RA_0RF0RE_1RB1LG_1LC0LE_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_42 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LB_1LB0LE_1RF1RE_0RG---_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RD_1LA0RB_1RB0RE_1LF1LE_0LG---_0LC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_43 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0RD_0LF1LB_1RG0LD_1RE0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0LD_0RF1RB_1LG0RD_1LE0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_44 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LE1LD_1RE0RD_1RF1LB_0RG0RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RE1RD_1LE0LD_1LF1RB_0LG0LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_45 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RD0LD_1LE0RF_1LB0RA_0RG0RC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LD0RD_1RE0LF_1RB0LA_0LG0LC_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_46 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB0LD_0LE0LC_1LB1RF_1LA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LB0RD_0RE0RC_1RB1LF_1RA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_47 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1RF_---1RD_0LF0RC_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1LF_---1LD_0RF0LC_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_48 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_0LE1LB_1RF0RA_1RE0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_0RE1RB_1LF0LA_1LE0LG_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_49 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_0LE1LB_1RF0RA_1RE0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_0RE1RB_1LF0LA_1LE0LG_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_50 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0RG_---0LB_1RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_1LD1LE_1RF0LG_---0RB_1LG0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_51 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RC0LD_0LE0LC_1RE0RF_1LG0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LC0RD_0RE0RC_1LE0LF_1RG0LG_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_52 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RE0LC_---1RF_1LD0RG_1LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RB_1LE0RC_---1LF_1RD0LG_1RD1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_53 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RE0LC_0RG1RF_1LD1RD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RB_1LE0RC_0LG1LF_1RD1LD_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_54 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RE0LB_0RB1RF_0RD1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LE0RB_0LB1LF_0LD1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_55 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RE0LB_1LA1RF_0RD0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LE0RB_1RA1LF_0LD0LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_56 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RE0LB_1LB1RF_0RD0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LE0RB_1RB1LF_0LD0LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_57 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE1LD_0LC0RF_1RD0LB_1RG0RE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RE1RD_0RC0LF_1LD0RB_1LG0LE_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_58 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE1LD_0LB1LE_1RF0LD_---1RG_0RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE1RD_0RB1RE_1LF0RD_---1LG_0LC0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_59 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE0RC_0LB0LE_---0RG_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE0LC_0RB0RE_---0LG_1LD0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_60 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RE0LD_1LC1RG_1RF0RE_1RA0RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LB_1LE0RD_1RC1LG_1LF0LE_1LA0LD_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_61 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA1RD_1RE1LD_---1RF_1LB1LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA1LD_1LE1RD_---1LF_1RB1RG_1RF0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_62 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_0LB1LB_0LA1RF_0RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_0RB1RB_0RA1LF_0LG0LA_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_63 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_0LB1LB_0LA1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_0RB1RB_0RA1LF_1LG0LA_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_64 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_0LB1LB_0LA1RF_1RG0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_0RB1RB_0RA1LF_1LG0LA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_65 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RF0LD_1LE0LB_1RA1LB_---1RG_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LD_0LF0RD_1RE0RB_1LA1RB_---1LG_1LC0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_66 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LE0LD_1LB0RA_1RF0LB_1RC0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LD_1RE0RD_1RB0LA_1LF0RB_1LC0LG_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_67 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LA0LD_1LA0LB_1RA0RF_0LC0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RA0RD_1RA0RB_1LA0LF_0RC0LG_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_68 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LA0LD_1LA0LB_1RA0RF_1RG0LC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RA0RD_1RA0RB_1LA0LF_1LG0RC_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_69 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LC_1LA1LC_1RA0LF_0LF0LG_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RC_1RA1RC_1LA0RF_0RF0RG_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_70 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LC_1LA1LC_1RA0LF_0LF1LG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RC_1RA1RC_1LA0RF_0RF1RG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_71 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LC_1LA1LC_1RA0LF_0LG0RD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RC_1RA1RC_1LA0RF_0RG0LD_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_72 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LC_1LA1LC_1RA0LF_0LG1RB_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RC_1RA1RC_1LA0RF_0RG1LB_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_73 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LE0LD_1RD1LE_1LG0RF_---0LA_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RE0RD_1LD1RE_1RG0LF_---0RA_1LA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_74 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1LE0LD_1RA0RD_1RA1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RB_1RE0RD_1LA0LD_1LA1LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_75 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE0LD_1LB1LG_1RA1LD_---0RD_1LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RE0RD_1RB1RG_1LA1RD_---0LD_1RE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_76 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_0LC0LB_1RA1LB_0RG1LE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RE1RD_0RC0RB_1LA1RB_0LG1RE_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_77 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_0LC0LB_1RA1LB_1RG1LE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RE1RD_0RC0RB_1LA1RB_1LG1RE_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_78 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_1LB0LE_1LA1RE_1RG0LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RE1RD_1RB0RE_1RA1LE_1LG0RD_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_79 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RD1LB_1RG1RE_1RD0LF_0RA0LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_0LD1RB_1LG1LE_1LD0RF_0LA0RB_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_80 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LB_0LE0LC_1RA1RG_1RA1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RB_0RE0RC_1LA1LG_1LA1LE_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_81 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD1LB_1RE0LC_---1RC_0RA1RG_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD1RB_1LE0RC_---1LC_0LA1LG_0RB0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_82 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD1LB_1RE0LC_---1RC_0RA1RG_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD1RB_1LE0RC_---1LC_0LA1LG_1RA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_83 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0RE0LA_---0LC_1LG0RD_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RF1RD_0LE0RA_---0RC_1RG0LD_1LA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_84 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RC1LD_1LB0LE_1LA1RE_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1LC1RD_1RB0RE_1RA1LE_1LG0RD_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_85 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RC1LD_1LB0LE_1LA1RE_1RG0LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LF_1LC1RD_1RB0RE_1RA1LE_1LG0RD_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_86 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LD1LB_1RE0LF_0RA0LF_0LD1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RD1RB_1LE0RF_0LA0RF_0RD1RF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_87 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LD1LB_1RE0LF_1LG0LF_0LD1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RD1RB_1LE0RF_1RG0RF_0RD1RF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_88 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LB_0RB1RE_1RF1RD_0LB---_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LG_1LD1RB_0LB1LE_1LF1LD_0RB---_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_89 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_0LB0LC_1LA1RF_1RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE0RD_0RB0RC_1RA1LF_1LG---_0LA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_90 : ~halts (TM_from_str "1RB0RA_1LC1LB_0LD0LB_1RE0RG_1RF1RC_---0RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RB_0RD0RB_1LE0LG_1LF1LC_---0LG_1LA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_91 : ~halts (TM_from_str "1RB0RA_1LC1LB_1LD0LB_1LE0RE_1RF0LD_---1RG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RB_1RD0RB_1RE0LE_1LF0RD_---1LG_1LA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_92 : ~halts (TM_from_str "1RB0RA_1LC1LB_1LD0LB_1RA0LE_1RE0RF_0RG0LB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RB_1RD0RB_1LA0RE_1LE0LF_0LG0RB_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_030_93 : ~halts (TM_from_str "1RB0RA_1LC1LB_1LD0RD_0RE0LB_---1RF_1RA0RG_1LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RB_1RD0LD_0LE0RB_---1LF_1LA0LG_1RF0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_94 : ~halts (TM_from_str "1RB0RA_1LC1LB_1RA0LD_1LE0RE_1RF0RC_---1RG_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RB_1LA0RD_1RE0LE_1LF0LC_---1LG_0RB1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_030_95 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD0LC_1LA1LC_---1RF_0LB0RG_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RE_0RD0RC_1RA1RC_---1LF_0RB0LG_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_030_96 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LE0LD_1LB1LF_1LA1RF_1RG0LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RE_0RE0RD_1RB1RF_1RA1LF_1LG0RD_---1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_97 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RE1LD_1LB0LE_0LC0RF_0RD1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LE1RD_1RB0RE_0RC0LF_0LD1LG_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_030_98 : ~halts (TM_from_str "1RB0RA_1LC1LF_0LF1RD_1LB1LE_1RG0LD_1LA1RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RF_0RF1LD_1RB1RE_1LG0RD_1RA1LE_---1LF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_030_99 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LD1LB_1RE0LB_0RF0RG_---0RD_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RD1RB_1LE0RB_0LF0LG_---0LD_1LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
