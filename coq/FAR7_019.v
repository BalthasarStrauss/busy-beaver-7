(* FAR7_019.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 19/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (7%uint63, 21%uint63); (9%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (10%uint63, 21%uint63); (4%uint63, 6%uint63); (11%uint63, 21%uint63); (4%uint63, 8%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (18%uint63, 21%uint63); (20%uint63, 21%uint63); (4%uint63, 19%uint63); (20%uint63, 21%uint63); (4%uint63, 19%uint63); (52%uint63, 22%uint63); (54%uint63, 23%uint63); (56%uint63, 24%uint63); (58%uint63, 25%uint63); (60%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (4%uint63, 35%uint63); (48%uint63, 21%uint63); (4%uint63, 35%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (4%uint63, 51%uint63); (34%uint63, 21%uint63); (4%uint63, 51%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (20%uint63, 21%uint63); (4%uint63, 37%uint63); (4%uint63, 44%uint63); (4%uint63, 38%uint63); (4%uint63, 45%uint63); (4%uint63, 39%uint63); (4%uint63, 47%uint63); (4%uint63, 40%uint63); (4%uint63, 49%uint63); (4%uint63, 41%uint63); (4%uint63, 50%uint63); (4%uint63, 50%uint63); (4%uint63, 42%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (22%uint63, 3%uint63); (23%uint63, 4%uint63); (24%uint63, 6%uint63); (13%uint63, 8%uint63); (49%uint63, 7%uint63); (50%uint63, 9%uint63); (25%uint63, 16%uint63); (51%uint63, 15%uint63); (14%uint63, 47%uint63); (26%uint63, 32%uint63); (27%uint63, 33%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (51%uint63, 17%uint63); (22%uint63, 18%uint63); (51%uint63, 30%uint63); (23%uint63, 31%uint63); (58%uint63, 61%uint63); (59%uint63, 62%uint63); (59%uint63, 62%uint63); (28%uint63, 47%uint63); (29%uint63, 47%uint63); (34%uint63, 47%uint63); (39%uint63, 47%uint63); (40%uint63, 47%uint63); (41%uint63, 47%uint63); (13%uint63, 19%uint63); (13%uint63, 20%uint63); (51%uint63, 30%uint63); (24%uint63, 35%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (13%uint63, 21%uint63); (49%uint63, 48%uint63); (27%uint63, 33%uint63); (27%uint63, 33%uint63); (27%uint63, 33%uint63); (13%uint63, 36%uint63); (13%uint63, 37%uint63); (13%uint63, 38%uint63); (22%uint63, 46%uint63); (59%uint63, 62%uint63); (59%uint63, 62%uint63); (59%uint63, 62%uint63); (23%uint63, 52%uint63); (25%uint63, 42%uint63); (50%uint63, 55%uint63); (56%uint63, 47%uint63); (57%uint63, 47%uint63); (60%uint63, 47%uint63); (24%uint63, 63%uint63); (23%uint63, 31%uint63); (23%uint63, 31%uint63); (51%uint63, 15%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (41%uint63, 47%uint63); (41%uint63, 47%uint63); (13%uint63, 45%uint63); (22%uint63, 54%uint63); (22%uint63, 54%uint63); (49%uint63, 48%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 13%uint63); (38%uint63, 14%uint63); (39%uint63, 16%uint63); (40%uint63, 17%uint63); (41%uint63, 19%uint63); (42%uint63, 23%uint63); (43%uint63, 27%uint63); (44%uint63, 29%uint63); (45%uint63, 31%uint63); (46%uint63, 37%uint63); (46%uint63, 37%uint63); (6%uint63, 47%uint63); (4%uint63, 15%uint63); (5%uint63, 22%uint63); (4%uint63, 18%uint63); (4%uint63, 20%uint63); (5%uint63, 24%uint63); (4%uint63, 21%uint63); (5%uint63, 25%uint63); (5%uint63, 28%uint63); (7%uint63, 63%uint63); (4%uint63, 26%uint63); (8%uint63, 63%uint63); (9%uint63, 63%uint63); (5%uint63, 33%uint63); (4%uint63, 30%uint63); (10%uint63, 63%uint63); (4%uint63, 32%uint63); (5%uint63, 35%uint63); (4%uint63, 34%uint63); (5%uint63, 36%uint63); (11%uint63, 63%uint63); (5%uint63, 36%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (4%uint63, 34%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (48%uint63, 49%uint63); (41%uint63, 52%uint63); (55%uint63, 54%uint63); (5%uint63, 56%uint63); (4%uint63, 34%uint63); (4%uint63, 50%uint63); (45%uint63, 51%uint63); (61%uint63, 57%uint63); (41%uint63, 60%uint63); (53%uint63, 63%uint63); (61%uint63, 62%uint63); (5%uint63, 56%uint63); (45%uint63, 51%uint63); (4%uint63, 58%uint63); (41%uint63, 60%uint63); (61%uint63, 62%uint63); (48%uint63, 49%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_019_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA1LE_1RF0LE_0RB1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA1RE_1LF0RE_0LB1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA1LE_1RF0LE_0RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA1RE_1LF0RE_0LB1LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_0RD1LE_1RC0LG_1RA---_1LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_0LD1RE_1LC0RG_1LA---_1RE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LB0RF_0LE0LB_1LA1LC_1LD1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RB0LF_0RE0RB_1RA1RC_1RD1LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0LB0LE_1LB1LF_0LD0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_0RB0RE_1RB1RF_0RD0RD_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0LB0LE_1LB1LF_0LD0RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_0RB0RE_1RB1RF_0RD0LE_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0LB0LE_1LB1LF_1RE0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_0RB0RE_1RB1RF_1LE0RD_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RE_1LE---_1LB1RF_0LB1LG_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LE_1RE---_1RB1LF_0RB1RG_0LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_0LE0LF_0LA1LA_1LD0RC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_0RE0RF_0RA1RA_1RD0LC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LE0RE_1RF0RA_---1RG_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RC_1RE0LE_1LF0LA_---1LG_0RC1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RG_1RE1LF_1LD1LC_1LA1RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0LG_1LE1RF_1RD1RC_1RA1LA_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_11 : ~halts (TM_from_str "1RB0LD_1RC0RD_0LD0LF_1RF1LE_0LC1LB_1RA0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LD_0RD0RF_1LF1RE_0RC1RB_1LA0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_12 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RA_1RF0LE_1LA1LF_1LD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LA_1LF0RE_1RA1RF_1RD0LG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_13 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RA_1RF0LE_1LA1LF_1LD1RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LA_1LF0RE_1RA1RF_1RD1LG_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RB_0LG1LC_0RF---_1RG0RE_1LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1LB_0RG1RC_0LF---_1LG0LE_1RA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_15 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_1LF1LA_1RA1LE_0RG1RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RA_1RF1RA_1LA1RE_0LG1LE_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LC1LE_0LD0RF_0RA1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LA_1RC1RE_0RD0LF_0LA1LG_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LC1LE_0LD0RF_1LG1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LA_1RC1RE_0RD0LF_1RG1LG_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LA_0RF---_0RD1LB_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RA_0LF---_0LD1RB_0LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LD_1LC0LB_1RB1RF_1RG0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RD_1RC0RB_1LB1LF_1LG0RB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LD_1LC0LB_1RB1RF_1RG1RA_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RD_1RC0RB_1LB1LF_1LG1LA_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LD_1LC0LB_1RB1RF_1RG1RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RD_1RC0RB_1LB1LF_1LG1LA_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF0RA_1RC0LF_0LC0RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1RF0LA_1LC0RF_0RC0LA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_23 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF0RA_1RC0LF_0LC0RC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1RF0LA_1LC0RF_0RC0LC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF0RA_1RC0LG_0LC0RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1RF0LA_1LC0RG_0RC0LA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_25 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LF0RA_1RC0LG_0LC0RC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1RF0LA_1LC0RG_0RC0LC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_26 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1LA0LC_0RA1RF_1RC1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1RA0RC_0LA1LF_1LC1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_27 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RG_1LA1LD_0RF1RA_---0RC_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LG_1RA1RD_0LF1LA_---0LC_1LD1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_28 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RG_1LG0LE_1LD0RF_0RA---_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LG_1RG0RE_1RD0LF_0LA---_0RA1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_29 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LE_1LC1LD_0RD0RA_1RG0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RA0RE_1RC1RD_0LD0LA_1LG0LE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_30 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA1RE_1LG1LE_1LA0RC_---1RA_1LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RA1LE_1RG1RE_1RA0LC_---1LA_1RC1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_31 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD1RE_1LE0LD_1LA1RG_---0RB_0RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_0LD1LE_1RE0RD_1RA1LG_---0LB_0LC0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_32 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD1RG_1LE0LB_0LB1LB_1LD1RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_0LD1LG_1RE0RB_0RB1RB_1RD1LB_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_33 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LA1LE_1LD0RF_1RB0RG_1RE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_1RA1RE_1RD0LF_1LB0LG_1LE0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_34 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LA_1RB0LE_1LC1LD_0RB0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RA_1LB0RE_1RC1RD_0LB0LG_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_35 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LC1LE_0LA0LD_0RE0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RF_1RC1RE_0RA0RD_0LE0LG_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_36 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LG0LE_1LC1LB_---0RA_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LG_0RG0RE_1RC1RB_---0LA_0LE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_37 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RB_0LA1LE_0LF0LC_0RD1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LB_0RA1RE_0RF0RC_0LD1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_38 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_1LA1LC_---1RA_0RG1LG_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LE_1RA1RC_---1LA_0LG1RG_1LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_39 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0RB1LE_1RA1LA_---0RG_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0LB1RE_1LA1RA_---0LG_0LE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_40 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_41 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_42 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0RC1LE_1RA1LA_---0RG_0RE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0LC1RE_1LA1RA_---0LG_0LE1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_43 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RA_1LA1LE_0RG0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LA_1RA1RE_0LG0RG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_44 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RA_1LA1LE_0RG1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LA_1RA1RE_0LG1LC_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_45 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RA_1LA1LE_0RG1RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LA_1RA1RE_0LG1LC_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_46 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RA_1LA1LE_1RG1RC_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LA_1RA1RE_1LG1LC_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_47 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RA_1LA1LE_1RG1RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LA_1RA1RE_1LG1LC_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_48 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RB_1LA0LE_1LD0LC_1RB0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LB_1RA0RE_1RD0RC_1LB0LG_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_49 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RA_1LE0LF_1LC0LE_1LB---_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD0LA_1RE0RF_1RC0RE_1RB---_1LA0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_50 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RA_1LE---_0LF0LG_1RG1LG_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LA_1RE---_0RF0RG_1LG1RG_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_51 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LA_1RF0LE_1RF1LC_0RA---_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RA_1LF0RE_1LF1RC_0LA---_0RA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_52 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LA_1RF0LE_1RF1LC_0RA---_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RA_1LF0RE_1LF1RC_0LA---_0RA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_53 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_---0LE_1LB1LG_0RC0RA_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LF_---0RE_1RB1RG_0LC0LA_0RE1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_54 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_0LA1LC_---0RF_1LA1RF_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_0RA1RC_---0LF_1RA1LF_0LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_55 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RC0LA_0RF0RD_1RA1LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LC0RA_0LF0LD_1LA1RC_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_56 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LE_1LA1LC_1RF1LD_---0RC_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RE_1RA1RC_1LF1RD_---0LC_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_019_57 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RB_0RA0RE_1RD1LF_0LE0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LB_0LA0LE_1LD1RF_0RE0RD_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_58 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA0RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_59 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA0RD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA0LD_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_60 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA0LE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_61 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA0RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA0LF_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_62 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_63 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA1LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA1RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_64 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA1LC_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_65 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA1LF_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_66 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1LA1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1RA1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_67 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF0LE_1RE1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF0RE_1LE1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_68 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RD_0LB0LE_0LF1RE_1LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LD_0RB0RE_0RF1LE_1RA0RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_69 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LF_1LE0LF_1RE0LD_0LE0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD0RF_1RE0RF_1LE0RD_0RE0RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_70 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RE_0LE0LF_1LA0RB_1LD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RB_0LD1LE_0RE0RF_1RA0LB_1RD1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_71 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RE_1LA1LB_1RF1RA_0RG1LD_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LE_1RA1RB_1LF1LA_0LG1RD_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_72 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA1RA_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA1LA_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_73 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LB1RA_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RB1LA_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_74 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD0RD_1RF0LE_0LC0RE_1LE1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD0LD_1LF0RE_0RC0LE_1RE1LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_75 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RA_1RG1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LA_1LG1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_76 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LD1RG_1RA0LE_1LF0RA_0LA0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RD_1RD1LG_1LA0RE_1RF0LA_0RA0RD_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_77 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RC_1LC1LD_1RF0LE_1RG---_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LC_1RC1RD_1LF0RE_1LG---_1LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_78 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0LA_0LE0RB_1LF0RA_0LA1LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD0RA_0RE0LB_1RF0LA_0RA1RE_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_79 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0LC_1LE0RE_1RF0RA_---1LB_0LB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD0RC_1RE0LE_1LF0LA_---1RB_0RB1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_80 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD1LE_1LE0RE_1RF0RA_---1LB_0LB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD1RE_1RE0LE_1LF0LA_---1RB_0RB1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_81 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RF_1LE1LD_1LC0RA_1RG1RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LF_1RE1RD_1RC0LA_1LG1LE_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_82 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LD_1RE1LC_1LE0RF_---0RG_0RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RD_1LE1RC_1RE0LF_---0LG_0LE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_019_83 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RF_0RC1LE_0LB0LA_0RD1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LF_0LC1RE_0RB0RA_0LD1LG_1LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_84 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LC1LD_1RE1LA_1LC0RF_---1RG_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_1RC1RD_1LE1RA_1RC0LF_---1LG_1RD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_85 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0LE_1RF0LC_0LD0RA_0RG1RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0RE_1LF0RC_0RD0LA_0LG1LD_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_86 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD---_0LA0RE_1RF0RA_1LG0RF_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LA_1LD---_0RA0LE_1LF0LA_1RG0LF_1RA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_019_87 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_1LC0LE_1LF0RE_1LC1LA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LG_1RC0RE_1RF0LE_1RC1RA_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_88 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RA_1RE0LD_0RF0RE_1LC0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1LA_1LE0RD_0LF0LE_1RC0LG_---1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_89 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RA_1RE0LD_0RF0RE_1LC1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1LA_1LE0RD_0LF0LE_1RC1LG_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_90 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA1RA_1LF1LE_1RC0LB_1RG1RE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA1LA_1RF1RE_1LC0RB_1LG1LE_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_91 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RA_0RB1LE_0LF1RF_0LC0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LA_0LB1RE_0RF1LF_0RC0LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_92 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RA_0RB1LE_0LF1RG_0LC0LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LA_0LB1RE_0RF1LG_0RC0RF_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_93 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RE_1RF1LC_0RG1RD_1LG0RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LE_1LF1RC_0LG1LD_1RG0LB_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_94 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0RE_1LC1LD_1LF0RC_1RG0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA0LE_1RC1RD_1RF0LC_1LG0LF_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_019_95 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RA_1RG1LA_0RF1RF_1LG0RC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA1LA_1LG1RA_0LF1LF_1RG0LC_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_019_96 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1RG0LC_0RB1RB_1RB1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_1LG0RC_0LB1LB_1LB1LG_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_97 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1LB0LC_0RF0LA_1RG---_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_1RB0RC_0LF0RA_1LG---_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_98 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LF_0LC0RD_0RA0RG_1LD1LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RF_0RC0LD_0LA0LG_1RD1RA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_019_99 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1LA_0LE0RE_1RF1LF_1LC0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1RA_0RE0LE_1LF1RF_1RC0LG_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
