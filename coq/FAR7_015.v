(* FAR7_015.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 15/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 4%uint63); (3%uint63, 9%uint63); (6%uint63, 49%uint63); (10%uint63, 12%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (18%uint63, 13%uint63); (19%uint63, 14%uint63); (11%uint63, 36%uint63); (15%uint63, 51%uint63); (17%uint63, 49%uint63); (21%uint63, 36%uint63); (23%uint63, 36%uint63); (24%uint63, 36%uint63); (5%uint63, 16%uint63); (27%uint63, 22%uint63); (5%uint63, 20%uint63); (28%uint63, 51%uint63); (29%uint63, 51%uint63); (19%uint63, 53%uint63); (43%uint63, 49%uint63); (50%uint63, 36%uint63); (44%uint63, 49%uint63); (45%uint63, 49%uint63); (30%uint63, 61%uint63); (31%uint63, 63%uint63); (52%uint63, 51%uint63); (5%uint63, 59%uint63); (5%uint63, 60%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (27%uint63, 39%uint63); (27%uint63, 46%uint63); (27%uint63, 47%uint63); (27%uint63, 48%uint63); (42%uint63, 36%uint63); (38%uint63, 63%uint63); (5%uint63, 34%uint63); (50%uint63, 36%uint63); (41%uint63, 63%uint63); (5%uint63, 35%uint63); (54%uint63, 49%uint63); (5%uint63, 56%uint63); (5%uint63, 57%uint63); (5%uint63, 58%uint63); (50%uint63, 36%uint63); (50%uint63, 36%uint63); (50%uint63, 36%uint63); (25%uint63, 12%uint63); (45%uint63, 49%uint63); (26%uint63, 12%uint63); (5%uint63, 62%uint63); (24%uint63, 36%uint63); (5%uint63, 55%uint63); (19%uint63, 53%uint63); (19%uint63, 53%uint63); (19%uint63, 53%uint63); (19%uint63, 53%uint63); (27%uint63, 22%uint63); (27%uint63, 22%uint63); (37%uint63, 12%uint63); (27%uint63, 22%uint63); (40%uint63, 12%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 5%uint63); (11%uint63, 7%uint63); (12%uint63, 8%uint63); (42%uint63, 2%uint63); (18%uint63, 29%uint63); (53%uint63, 3%uint63); (24%uint63, 38%uint63); (25%uint63, 39%uint63); (21%uint63, 14%uint63); (23%uint63, 16%uint63); (53%uint63, 9%uint63); (53%uint63, 10%uint63); (35%uint63, 20%uint63); (61%uint63, 39%uint63); (50%uint63, 27%uint63); (61%uint63, 39%uint63); (51%uint63, 28%uint63); (53%uint63, 13%uint63); (41%uint63, 36%uint63); (47%uint63, 59%uint63); (53%uint63, 19%uint63); (44%uint63, 40%uint63); (53%uint63, 22%uint63); (53%uint63, 15%uint63); (53%uint63, 17%uint63); (58%uint63, 37%uint63); (47%uint63, 59%uint63); (47%uint63, 59%uint63); (18%uint63, 29%uint63); (51%uint63, 28%uint63); (58%uint63, 55%uint63); (44%uint63, 40%uint63); (58%uint63, 56%uint63); (44%uint63, 40%uint63); (53%uint63, 26%uint63); (61%uint63, 39%uint63); (61%uint63, 39%uint63); (18%uint63, 29%uint63); (18%uint63, 29%uint63); (61%uint63, 39%uint63); (53%uint63, 32%uint63); (42%uint63, 2%uint63); (51%uint63, 52%uint63); (53%uint63, 34%uint63); (51%uint63, 54%uint63); (51%uint63, 28%uint63); (53%uint63, 30%uint63); (51%uint63, 28%uint63); (58%uint63, 56%uint63); (53%uint63, 31%uint63); (53%uint63, 33%uint63); (47%uint63, 59%uint63); (42%uint63, 2%uint63); (47%uint63, 59%uint63); (61%uint63, 39%uint63); (61%uint63, 39%uint63); (44%uint63, 40%uint63); (53%uint63, 57%uint63); (18%uint63, 29%uint63); (35%uint63, 20%uint63); (53%uint63, 43%uint63); (44%uint63, 40%uint63); (44%uint63, 40%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 52%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_015_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0LC0LE_0RF0RG_1RA0RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0RC0RE_0LF0LG_1LA0LD_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0LC0LE_0RF0RG_1RA1LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0RC0RE_0LF0LG_1LA1RA_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA0RB_0RF---_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA0LB_0LF---_1LG1LE_0LA1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA0RF_0RF---_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA0LF_0LF---_1LG1LE_0LA1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA1RF_0RF---_1RD1LG_0RB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA1LF_0LF---_1LD1RG_0LB0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA1RF_0RF---_1RD1LG_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA1LF_0LF---_1LD1RG_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA1RF_0RF---_1RD1LG_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA1LF_0LF---_1LD1RG_1LC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA1RF_0RF---_1RD1LG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LA1LF_0LF---_1LD1RG_1LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RD0RA_1RF---_1RG1LD_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LD0LA_1LF---_1LG1RD_1LB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA0RG_1RF1LE_---0RD_1LC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA0LG_1LF1RE_---0LD_1RC0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0LD_1LA0LB_0RA---_1RG0RF_0LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RF0RD_1RA0RB_0LA---_1LG0LF_0RC1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RA1LD_0LC0LE_0RG0RF_1RE---_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1LA1RD_0RC0RE_0LG0LF_1LE---_1LA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE1LD_0LC0LE_0RF0RG_1RA1LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1LE1RD_0RC0RE_0LF0LG_1LA1RA_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE0RD_0RB1RE_1LA0LB_0RD0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RE0LD_0LB1LE_1RA0RB_0LD0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LF1LD_1RE0LF_1RA1LA_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RF1RD_1LE0RF_1LA1RA_0LE0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1LD_1RE0LF_1RA1LA_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1RD_1LE0RF_1LA1RA_0LE0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_16 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE0RD_1RC0RD_1LA0LE_0RA0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE0LD_1LC0LD_1RA0RE_0LA0LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_17 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE1LD_1LB0RE_1LA0RA_---1RG_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE1RD_1RB0LE_1RA0LA_---1LG_1RD0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_18 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1RE0LF_1RA1LA_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1LE0RF_1LA1RA_0LE0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_19 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE0LD_1LB0RC_1RA0RD_---1RG_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE0RD_1RB0LC_1LA0LD_---1LG_0RA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RF1LD_1RE0LF_1RA1LA_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LF_1LF1RD_1LE0RF_1LA1RA_0LE0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_21 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD0LB_0LE0LC_1RF1LF_0RA0RF_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD0RB_0RE0RC_1LF1RF_0LA0LF_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_22 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LB_0LB0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RB_0RB0LE_---1LF_1LD0LF_1LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_23 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LB_1LA0RE_---1RF_0RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RB_1RA0LE_---1LF_0LD0LF_1LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LB_1RA0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RB_1LA0LE_---1LF_1LD0LF_1LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_25 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LB_1RG0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RB_1LG0LE_---1LF_1LD0LF_1LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_26 : ~halts (TM_from_str "1RB0LC_1RC---_0LA1LD_1LE0RF_0LA0RA_1RG1RF_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC---_0RA1RD_1RE0LF_0RA0LA_1LG1LF_0LD1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_27 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LF_1RE1LE_0LA1LF_1LE0RG_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RF_1LE1RE_0RA1RF_1RE0LG_0LD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_28 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA0RA_1RF1RD_0RG0RF_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA0LA_1LF1LD_0LG0LF_1RC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_29 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1RE_1LE1RA_0LA1LF_1LD0RG_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC---_1LD1LE_1RE1LA_0RA1RF_1RD0LG_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_30 : ~halts (TM_from_str "1RB0LC_1RC0LB_1LD1RB_0LA0RE_---1RF_0RC1RG_1RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RB_1RD1LB_0RA0LE_---1LF_0LC1LG_1LD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_31 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0RA_0LE---_1LE1LF_0LG1LB_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RC_0LD0LA_0RE---_1RE1RF_0RG1RB_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_32 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD0RA_0LE---_1LF1LB_0LG1LE_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RC_0LD0LA_0RE---_1RF1RB_0RG1RE_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_33 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RA_1RE0LD_0RF0RE_1LC1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1LA_1LE0RD_0LF0LE_1RC1LG_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_34 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD0RB_1RE0LA_0RF1LC_1LA1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RF_0LD0LB_1LE0RA_0LF1RC_1RA1LG_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_35 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD---_0RE1LA_1LF0RA_0LB0RD_0LF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0RG_0LD---_0LE1RA_1RF0LA_0RB0LD_0RF1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_36 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0RG_1LE0LF_0LF0LB_1LB1LE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD0LG_1RE0RF_0RF0RB_1RB1RE_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_37 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1RG_1LE0LF_0LF0LB_1LB1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD1LG_1RE0RF_0RF0RB_1RB1RE_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_38 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_0LE0RG_0RF0LG_0RB---_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_0RE0LG_0LF0RG_0LB---_1LF1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_39 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_0RG0RD_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_0LG0LD_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_40 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_0RG0RD_1RB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_0LG0LD_1LB1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_41 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_1RG0RD_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_1LG0LD_0RB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_42 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_1RG0RD_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_1LG0LD_0RB1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_43 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_1RG0RD_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_1LG0LD_0RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_44 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LE_1RG1LE_1RF1LA_0RD0RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RE_1LG1RE_1LF1RA_0LD0LE_---0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_45 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RB_---0RE_1RA1LF_0LE0LG_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LB_---0LE_1LA1RF_0RE0RG_1LB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_46 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RB_1LE0LD_1RF0LC_---0RG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LB_1RE0RD_1LF0RC_---0LG_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_47 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RB_1LE0LD_1RF0LC_---0RG_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LB_1RE0RD_1LF0RC_---0LG_1LB1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_48 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RB_1LE0LD_1RF0LC_---1RG_0LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LB_1RE0RD_1LF0RC_---1LG_0RB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_49 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RE_1LA0LD_0RF0RG_0LC1LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LE_1RA0RD_0LF0LG_0RC1RB_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_50 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RE_1LA0LD_1RF0RG_1LB0RE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LE_1RA0RD_1LF0LG_1RB0LE_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_51 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD1RG_1RE0LF_1LD0RD_1RC1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD1LG_1LE0RF_1RD0LD_1LC1RA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_52 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_0RE1LF_0RD1RF_1LC1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RA0RD_0LE1RF_0LD1LF_1RC1LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_53 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_1LC0LE_1RF1RE_0RG---_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RA0RD_1RC0RE_1LF1LE_0LG---_0LA1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_015_54 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LC1LF_0RA0RG_1RE1RB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_0RC1RF_0LA0LG_1LE1LB_0LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_55 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LB0LA_1RF---_0RG1RF_0RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_0RB0RA_1LF---_0LG1LF_0LB0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_56 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LB0LA_1RA1RF_0LB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_1RB0RA_1LA1LF_0RB1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_57 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LB_0LE1LA_0RA1RF_1RG---_0LC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RB_0RE1RA_0LA1LF_1LG---_0RC0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_58 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RF_1LA0LD_1RA1RG_0LG0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LF_1RA0RD_1LA1LG_0RG0RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_59 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RG_1LA0LA_1RF0RD_0RC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LG_1RA0RA_1LF0LD_0LC1RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_60 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_0LE1LD_1LA0RF_1RA---_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_0RE1RD_1RA0LF_1LA---_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_61 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1LG0LE_0LG1LA_1LC---_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1RG0RE_0RG1RA_1RC---_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_62 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_0RE0LB_0LB1RE_1RG---_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA0RD_0LE0RB_0RB1LE_1LG---_1LD1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_63 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0RD_0LE1RB_1LC1RA_0RD1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA0LD_0RE1LB_1RC1LA_0LD1LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_64 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1LD_0LE0RG_0LB0LC_1RD---_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA1RD_0RE0LG_0RB0RC_1LD---_0LA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_65 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1RD_0LE0LG_---1LC_1RE0LG_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA1LD_0RE0RG_---1RC_1LE0RG_1LG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_66 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RB_0LF0LE_1LA0LD_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LB_0RF0RE_1RA0RD_1LA1LG_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_67 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RB_0RG0LE_1LC1RF_0RA---_1LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LB_0LG0RE_1RC1LF_0LA---_1RA0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_68 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RB_1RF0LE_1LC1RF_0RA0LG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LB_1LF0RE_1RC1LF_0LA0RG_---1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_69 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LE_1LD0LA_1LC0RB_0LA0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RE_1RD0RA_1RC0LB_0RA0LG_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_70 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RB_1LA1RE_1LE0LF_1LC1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LB_1RA1LE_1RE0RF_1RC1LG_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_71 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE0RA_0RD0LF_---1LC_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE0LA_0LD0RF_---1RC_1LC0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_015_72 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE0RA_1LF0RG_1LD0LF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE0LA_1RF0LG_1RD0RF_1LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_73 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_0LC0RE_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_0RC0LE_0LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_74 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_0LC0RE_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_0RC0LE_0LA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_75 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_0LC0RE_0RA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_0RC0LE_0LA1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_76 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_1LG0RE_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_1RG0LE_0LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_77 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_1LG0RE_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_1RG0LE_0LA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_78 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_1RE1LC_0RF---_1LG0RE_0RA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA0RD_1LE1RC_0LF---_1RG0LE_0LA1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_79 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA1LD_0LE0LB_1RF0RF_1RA---_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA1RD_0RE0RB_1LF0LF_1LA---_1LD0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_80 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LC_1RE1LC_---0RF_1RA1RE_0RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0RC_1LE1RC_---0LF_1LA1LE_0LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_81 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD0RE_0LA0LE_1RF0LF_0LB1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1RA_1RD0LE_0RA0RE_1LF0RF_0RB1LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_82 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD0RD_0RE0RA_---1RF_1LB0RB_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD0LD_0LE0LA_---1LF_1RB0LB_0RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_83 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0RE_1LA1LD_0LF0RG_0RA---_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD0LE_1RA1RD_0RF0LG_0LA---_1LF1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_84 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0RE_1LA1LD_1RB0RF_1RG1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD0LE_1RA1RD_1LB0LF_1LG1RB_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_85 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD1LD_1RE1LC_0RF1LA_1RG0RE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD1RD_1LE1RC_0LF1RA_1LG0LE_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_015_86 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0LD_1RB0LE_1LA0RF_1RE0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0RD_1LB0RE_1RA0LF_1LE0LG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_87 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0LD_1RE1LC_0RF1RF_0RG1LA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0RD_1LE1RC_0LF1LF_0LG1RA_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_88 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0LD_1RE1LC_1RB1RF_1RG1LG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0RD_1LE1RC_1LB1LF_1LG1RG_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_89 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_0LA0LE_1LA0RF_0RG---_0RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LB_0RA0RE_1RA0LF_0LG---_0LE1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_015_90 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_0LA0LE_1LA0RF_0RG---_1RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LB_0RA0RE_1RA0LF_0LG---_1LE1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_91 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LG_0LA0RE_---1RF_1RD0RG_1LD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1RG_0RA0LE_---1LF_1LD0LG_1RD0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_92 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RF_1RD0LE_1LA0RB_1RE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LF_1LD0RE_1RA0LB_1LE1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_93 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0LE_1LC1RE_1LA0RF_0RD1RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0RE_1RC1LE_1RA0LF_0LD1LG_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_015_94 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RE1RD_0RG1RF_1RA0RB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LE1LD_0LG1LF_1LA0LB_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_95 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB0RF_0LF0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LA_1LB0LF_0RF0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_96 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RE_1RB0RF_0LF0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LE_1LB0LF_0RF0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_97 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RE_1RB0RF_0LF0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LE_1LB0LF_0RF0LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_98 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RF_0RF0RC_1RG1LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LF_0LF0LC_1LG1RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_015_99 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RF_0RF0RC_1RG1LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LF_0LF0LC_1LG1RG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
