(* FAR7_037.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 37/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (11%uint63, 3%uint63); (12%uint63, 4%uint63); (13%uint63, 5%uint63); (14%uint63, 6%uint63); (15%uint63, 7%uint63); (36%uint63, 10%uint63); (8%uint63, 17%uint63); (8%uint63, 18%uint63); (36%uint63, 16%uint63); (8%uint63, 21%uint63); (8%uint63, 23%uint63); (8%uint63, 26%uint63); (8%uint63, 27%uint63); (8%uint63, 29%uint63); (36%uint63, 45%uint63); (9%uint63, 19%uint63); (9%uint63, 20%uint63); (11%uint63, 34%uint63); (11%uint63, 35%uint63); (9%uint63, 22%uint63); (11%uint63, 38%uint63); (9%uint63, 24%uint63); (11%uint63, 40%uint63); (11%uint63, 41%uint63); (9%uint63, 25%uint63); (9%uint63, 28%uint63); (11%uint63, 42%uint63); (9%uint63, 30%uint63); (11%uint63, 46%uint63); (14%uint63, 43%uint63); (14%uint63, 44%uint63); (14%uint63, 47%uint63); (12%uint63, 49%uint63); (12%uint63, 50%uint63); (8%uint63, 60%uint63); (14%uint63, 48%uint63); (12%uint63, 51%uint63); (14%uint63, 48%uint63); (12%uint63, 52%uint63); (12%uint63, 53%uint63); (12%uint63, 57%uint63); (58%uint63, 62%uint63); (59%uint63, 63%uint63); (36%uint63, 45%uint63); (12%uint63, 57%uint63); (61%uint63, 63%uint63); (61%uint63, 63%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 37%uint63); (13%uint63, 39%uint63); (36%uint63, 16%uint63); (36%uint63, 16%uint63); (11%uint63, 46%uint63); (13%uint63, 39%uint63); (8%uint63, 29%uint63); (8%uint63, 29%uint63); (9%uint63, 56%uint63); (8%uint63, 29%uint63); (36%uint63, 54%uint63); (36%uint63, 55%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (12%uint63, 3%uint63); (8%uint63, 11%uint63); (14%uint63, 6%uint63); (15%uint63, 16%uint63); (18%uint63, 22%uint63); (25%uint63, 39%uint63); (14%uint63, 10%uint63); (26%uint63, 44%uint63); (20%uint63, 24%uint63); (15%uint63, 16%uint63); (12%uint63, 7%uint63); (34%uint63, 44%uint63); (12%uint63, 9%uint63); (17%uint63, 6%uint63); (19%uint63, 33%uint63); (12%uint63, 13%uint63); (14%uint63, 23%uint63); (28%uint63, 6%uint63); (14%uint63, 29%uint63); (50%uint63, 44%uint63); (15%uint63, 16%uint63); (20%uint63, 24%uint63); (15%uint63, 16%uint63); (14%uint63, 27%uint63); (14%uint63, 30%uint63); (43%uint63, 38%uint63); (12%uint63, 21%uint63); (20%uint63, 24%uint63); (47%uint63, 40%uint63); (48%uint63, 41%uint63); (49%uint63, 42%uint63); (37%uint63, 35%uint63); (14%uint63, 31%uint63); (54%uint63, 35%uint63); (50%uint63, 44%uint63); (59%uint63, 6%uint63); (15%uint63, 16%uint63); (15%uint63, 16%uint63); (15%uint63, 16%uint63); (15%uint63, 16%uint63); (15%uint63, 16%uint63); (14%uint63, 29%uint63); (15%uint63, 16%uint63); (49%uint63, 42%uint63); (49%uint63, 42%uint63); (14%uint63, 29%uint63); (14%uint63, 29%uint63); (14%uint63, 29%uint63); (14%uint63, 32%uint63); (50%uint63, 44%uint63); (26%uint63, 44%uint63); (26%uint63, 44%uint63); (59%uint63, 6%uint63); (26%uint63, 44%uint63); (34%uint63, 44%uint63); (34%uint63, 44%uint63); (34%uint63, 44%uint63); (12%uint63, 36%uint63); (26%uint63, 44%uint63); (26%uint63, 44%uint63); (26%uint63, 44%uint63); (34%uint63, 44%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 10%uint63); (8%uint63, 6%uint63); (5%uint63, 23%uint63); (18%uint63, 11%uint63); (9%uint63, 37%uint63); (7%uint63, 14%uint63); (7%uint63, 15%uint63); (36%uint63, 20%uint63); (12%uint63, 21%uint63); (13%uint63, 50%uint63); (25%uint63, 19%uint63); (42%uint63, 22%uint63); (16%uint63, 23%uint63); (17%uint63, 23%uint63); (48%uint63, 28%uint63); (51%uint63, 29%uint63); (7%uint63, 33%uint63); (47%uint63, 37%uint63); (27%uint63, 50%uint63); (24%uint63, 49%uint63); (30%uint63, 50%uint63); (26%uint63, 63%uint63); (43%uint63, 55%uint63); (7%uint63, 32%uint63); (25%uint63, 44%uint63); (42%uint63, 22%uint63); (34%uint63, 50%uint63); (35%uint63, 50%uint63); (42%uint63, 22%uint63); (51%uint63, 53%uint63); (38%uint63, 23%uint63); (31%uint63, 23%uint63); (42%uint63, 40%uint63); (42%uint63, 41%uint63); (7%uint63, 57%uint63); (39%uint63, 63%uint63); (51%uint63, 29%uint63); (25%uint63, 61%uint63); (45%uint63, 50%uint63); (46%uint63, 50%uint63); (7%uint63, 57%uint63); (7%uint63, 60%uint63); (47%uint63, 37%uint63); (42%uint63, 22%uint63); (42%uint63, 22%uint63); (36%uint63, 20%uint63); (7%uint63, 33%uint63); (59%uint63, 49%uint63); (52%uint63, 63%uint63); (7%uint63, 33%uint63); (25%uint63, 61%uint63); (54%uint63, 50%uint63); (42%uint63, 62%uint63); (47%uint63, 37%uint63); (51%uint63, 53%uint63); (56%uint63, 23%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (38%uint63, 23%uint63); (47%uint63, 37%uint63); (46%uint63, 50%uint63); (58%uint63, 49%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (13%uint63, 9%uint63); (5%uint63, 12%uint63); (25%uint63, 10%uint63); (29%uint63, 11%uint63); (14%uint63, 35%uint63); (15%uint63, 36%uint63); (16%uint63, 37%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (17%uint63, 34%uint63); (44%uint63, 9%uint63); (29%uint63, 21%uint63); (29%uint63, 22%uint63); (29%uint63, 23%uint63); (31%uint63, 30%uint63); (45%uint63, 37%uint63); (46%uint63, 37%uint63); (48%uint63, 37%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (4%uint63, 20%uint63); (27%uint63, 58%uint63); (49%uint63, 9%uint63); (43%uint63, 40%uint63); (29%uint63, 32%uint63); (55%uint63, 37%uint63); (50%uint63, 9%uint63); (4%uint63, 24%uint63); (53%uint63, 9%uint63); (4%uint63, 28%uint63); (38%uint63, 63%uint63); (26%uint63, 52%uint63); (54%uint63, 34%uint63); (57%uint63, 34%uint63); (59%uint63, 34%uint63); (29%uint63, 42%uint63); (55%uint63, 37%uint63); (4%uint63, 33%uint63); (61%uint63, 60%uint63); (4%uint63, 39%uint63); (53%uint63, 9%uint63); (44%uint63, 9%uint63); (29%uint63, 23%uint63); (29%uint63, 23%uint63); (51%uint63, 63%uint63); (29%uint63, 23%uint63); (44%uint63, 9%uint63); (44%uint63, 9%uint63); (29%uint63, 56%uint63); (41%uint63, 52%uint63); (44%uint63, 9%uint63); (31%uint63, 30%uint63); (29%uint63, 23%uint63); (4%uint63, 39%uint63); (31%uint63, 30%uint63); (62%uint63, 34%uint63); (31%uint63, 30%uint63); (4%uint63, 47%uint63); (53%uint63, 9%uint63); (31%uint63, 30%uint63); (62%uint63, 34%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_037_00 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LB---_1RG0LE_1LF0RD_0LD1LA_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1RD_0RB---_1LG0RE_1RF0LD_0RD1RA_0LA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_01 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB---_1RG0LE_1LF0RD_0LD1LA_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB---_1LG0RE_1RF0LD_0RD1RA_0LA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_02 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0RG_0LF1RE_---0LB_1LC0LC_0LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0LG_0RF1LE_---0RB_1RC0RC_0RF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_03 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0RE_1LC---_0LF0LE_1LG1LE_1RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0LE_1RC---_0RF0RE_1RG1RE_1LB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0RE_1LC0RG_0LF0LE_1LA1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0LE_1RC0LG_0RF0RE_1RA1RE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_05 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0RE_1LC0RG_0LF0LE_1LA1LE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0LE_1RC0LG_0RF0RE_1RA1RE_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_06 : ~halts (TM_from_str "1RB0RD_1RC1RA_0RD0RB_1LE0RG_0LF0LC_1LA1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0LD0LB_1RE0LG_0RF0RC_1RA1RE_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_07 : ~halts (TM_from_str "1RB0RD_1RC1RA_0RD0RB_1LE1RG_0LF0LC_1LA1LE_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0LD0LB_1RE1LG_0RF0RC_1RA1RE_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_08 : ~halts (TM_from_str "1RB0RD_1RC1RA_0RD0RB_1LE1RG_0LF0LC_1LA1LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LA_0LD0LB_1RE1LG_0RF0RC_1RA1RE_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1LG0LE_1RF1LD_1RA1RG_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RB---_1RG0RE_1LF1RD_1LA1LG_1RE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_10 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LA0RC_1LA0RG_1LF1RA_1LC0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LE_0RA0LC_1RA0LG_1RF1LA_1RC0RD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_11 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1LE_1RG0LC_0LF0RB_1LC1RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1RE_1LG0RC_0RF0LB_1RC1LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LF_1RA1LE_0LD0LA_1RB0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RF_1LA1RE_0RD0RA_1LB0LG_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LG_1RA1LE_0LD0LA_1RB---_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RG_1LA1RE_0RD0RA_1LB---_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LG_1RA1LE_0LD0LA_1RB---_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RG_1LA1RE_0RD0RA_1LB---_0RC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_15 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LF_1RA1LE_0LD0LA_1RB0RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RF_1LA1RE_0RD0RA_1LB0LG_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_16 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RA_1RB0LE_1LB0LC_0RG0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LA_1LB0RE_1RB0RC_0LG0RD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_037_17 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RB_1RA0LE_0RC0LD_1RA1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LB_1LA0RE_0LC0RD_1LA1LG_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_18 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RE_1LC0RA_0LF0LE_1LA1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LE_1RC0LA_0RF0RE_1RA1RE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_19 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RE_1LC0RA_0LF0LE_1LA1LE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LE_1RC0LA_0RF0RE_1RA1RE_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_20 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RE_1LC0RG_0LF0LE_1LA1LE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LE_1RC0LG_0RF0RE_1RA1RE_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1LC_0RE0LC_---1RF_0LG0RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1RC_0LE0RC_---1LF_0RG0LG_1LF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1LC_1RE0LC_---0LF_0LG0RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1RC_1LE0RC_---0RF_0RG0LG_1LF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_23 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD---_1LE0LA_1RF0LD_1RD1RG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD---_1RE0RA_1LF0RD_1LD1LG_1LF0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_24 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RF1RD_0RD1RG_0LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LF1LD_0LD1LG_0RD0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_25 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RF1RD_0RD1RG_0LD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LF1LD_0LD1LG_0RD1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_26 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RF1RD_0RD1RG_0LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LF1LD_0LD1LG_0RG0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_27 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RF1RD_0RD1RG_0LG1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LF1LD_0LD1LG_0RG1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_037_28 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RG0RF_1RD1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LG0LF_1LD1LG_0LD1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_29 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1RD_1LC0RD_0RG0RF_1RB0LB_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RE1LD_1RC0LD_0LG0LF_1LB0RB_1LC1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_30 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1RD_1LC0RD_0RG0RF_1RD0LB_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RE1LD_1RC0LD_0LG0LF_1LD0RB_1LC1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_31 : ~halts (TM_from_str "1RB0RE_0LC---_1LF0RD_1RE0LB_1RC0LG_1RA1LC_1RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1RF0LD_1LE0RB_1LC0RG_1LA1RC_1LF1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_32 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LD_1RA0LF_0LF0LG_1RG1LE_0RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RD_1LA0RF_0RF0RG_1LG1RE_0LC0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_33 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1LD_1LA1LC_1RF1RG_1LC---_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1RD_1RA1RC_1LF1LG_1RC---_1LA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_34 : ~halts (TM_from_str "1RB0RE_0LC0LD_0RF1LD_1LA0LE_1LB0RB_1RG---_1RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RD_0LF1RD_1RA0RE_1RB0LB_1LG---_1LE1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_35 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LD1LC_1RA1LF_1RG0RF_0LB0RF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RD_1RD1RC_1LA1RF_1LG0LF_0RB0LF_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_36 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RE1LD_1LB0LA_0RF---_1RG1RA_1RD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RD_1LE1RD_1RB0RA_0LF---_1LG1LA_1LD1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_37 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RF0LD_0RE1LB_1RF---_1RG1RA_1LC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RF_1LF0RD_0LE1RB_1LF---_1LG1LA_1RC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_38 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_0RE1LB_1RF0RA_---1RA_1RD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RD1RC_0LE1RB_1LF0LA_---1LA_1LD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_39 : ~halts (TM_from_str "1RB0RE_0LC0RB_1LF1LD_0RA0LB_1LB1RG_1LA1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LB_1RF1RD_0LA0RB_1RB1LG_1RA1RE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_40 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RF_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LC_0LD1LC_1RE1LF_1RF1RE_0LG0RE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_41 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LD1LC_1RA0LB_0RG1RF_1LB1RD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LD_1RD1RC_1LA0RB_0LG1LF_1RB1LD_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_42 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RD1LD_1LE0RA_0LF0LC_1RG0LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LF_0LD1RD_1RE0LA_0RF0RC_1LG0RE_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_43 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LF_1RF0RD_1LB0RE_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RF_1LF0LD_1RB0LE_---1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_44 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1LD_1RE0LF_0RB1RD_0LA1LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF1RD_1LE0RF_0LB1LD_0RA1RD_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_45 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RE0LD_1LC1LA_---1RF_1RD0RD_1LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC0LG_1LE0RD_1RC1RA_---1LF_1LD0LD_1RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_46 : ~halts (TM_from_str "1RB0RE_0LC1LB_0RF0RD_1RE0LB_1LD1RC_1LE1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1RB_0LF0LD_1LE0RB_1RD1LC_1RE1LG_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_47 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RE0LA_1LF1RF_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RB_1LE0RA_1RF1LF_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_48 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0LE0RD_1RF0LG_1RA---_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_0RE0LD_1LF0RG_1LA---_0RE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_49 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RE1RD_1LE---_0RG0LF_1LB0LE_0RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LA_1LE1LD_1RE---_0LG0RF_1RB0RE_0LD1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_50 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LF1LA_1LC0RC_0RG1LB_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LD_1RF1RA_1RC0LC_0LG1RB_1LG0RD_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_51 : ~halts (TM_from_str "1RB0RE_0LC1RE_0RA1LD_1LB0LD_1RG0LF_---0RB_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LE_0LA1RD_1RB0RD_1LG0RF_---0LB_0LD1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_52 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LA1LD_0RA0RB_1LB0RG_0RB0RC_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RA1RD_0LA0LB_1RB0LG_0LB0LC_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_53 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LA1LD_0RA0RB_1LB0RG_1RC0RC_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RA1RD_0LA0LB_1RB0LG_1LC0LC_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_54 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD0RC_0LE0LB_1LA1LB_0RC0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD0LC_0RE0RB_1RA1RB_0LC0LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_55 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1LE0RD_0LF0RG_1RA1RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1RC_1RE0LD_0RF0LG_1LA1LD_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_037_56 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0LA0RE_1LF1RG_1LD0LD_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RE_0RA0LE_1RF1LG_1RD0RD_1LA0LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_57 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_0LE1RA_1RF0RE_1LC0RC_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RG_0RE1LA_1LF0LE_1RC0LC_0RF1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_58 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_1LA1RA_0LC1RF_1LC0RC_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RG_1RA1LA_0RC1LF_1RC0LC_0RF1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_59 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_1LA1RA_1RF1RF_1LC0RC_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RG_1RA1LA_1LF1LF_1RC0LC_0RF1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_60 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RG_1RE1RC_1LF0RB_0LG0RA_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0LG_1LE1LC_1RF0LB_0RG0LA_0RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_61 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RG_1RE1RC_1LF1RB_0LG0RA_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0LG_1LE1LC_1RF1LB_0RG0LA_0RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_62 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RA_0LA1RD_0RF0RG_1LF1RG_1LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LA_0RA1LD_0LF0LG_1RF1LG_1RD0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_63 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0LE_1LE1LC_1RA0RF_0RG0LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0RE_1RE1RC_1LA0LF_0LG0RC_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_64 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0LE_1LE1LC_1RA0RF_0RG0LC_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0RE_1RE1RC_1LA0LF_0LG0RC_---1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_65 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD---_1LE1RE_1RG1LF_0LE0RD_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RA_1LD---_1RE1LE_1LG1RF_0RE0LD_1LB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_66 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LB0RA_1LF1LB_1RD0RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RB0LA_1RF1RB_1LD0LG_---0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_67 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LE0LF_1RG1LA_0LC0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LA_0RE0RF_1LG1RA_0RC0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_68 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RA_0LE0LG_1RB1RF_1LB---_0LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1LA_0RE0RG_1LB1LF_1RB---_0RB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_69 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1LF_1LB0LG_1RF0LD_1RA---_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1RF_1RB0RG_1LF0RD_1LA---_0RA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_70 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1LF_1LB0LG_1RF0LD_1RA---_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1RF_1RB0RG_1LF0RD_1LA---_0RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_71 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0RC_1LE0RA_0RG1LF_0LD0LA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD0LC_1RE0LA_0LG1RF_0RD0RA_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_72 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0RF_1LE0RA_0RG1LF_0LD0LA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD0LF_1RE0LA_0LG1RF_0RD0RA_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_73 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0RF_1LE0RA_1RG1LF_0LD0LA_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD0LF_1RE0LA_1LG1RF_0RD0RA_---1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_74 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LG_0LE0LA_1RA0RF_0LC---_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0RG_0RE0RA_1LA0LF_0RC---_1RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_75 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0RF_1LE1LB_1RB0LF_1LC1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0LF_1RE1RB_1LB0RF_1RC1LG_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_76 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LA0LB_0LD0LC_0RB0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LF_1RA0RB_0RD0RC_0LB0LG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_77 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LA0LB_0LD0LC_0RB0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LF_1RA0RB_0RD0RC_0LB0LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_037_78 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RG_1LA0LB_0LD0LF_1LD---_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LG_1RA0RB_0RD0RF_1RD---_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_037_79 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LA_0LE0LD_1RF1LC_1RA1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD1RA_0RE0RD_1LF1RC_1LA1LG_---1LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_037_80 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_1LC0LE_1RF0LC_0RG---_1LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD1LA_1RC0RE_1LF0RC_0LG---_1RB1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_81 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0LE0LA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0RE0RA_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_82 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0LE0LA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0RE0RA_---1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_83 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0LE0LA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0RE0RA_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_84 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0LE0LA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0RE0RA_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_85 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0LE0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0RE0RA_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_86 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0RG0LA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0LG0RA_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_87 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_0RG0LA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_0LG0RA_---1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_88 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE0RG_1RA1LF_1RG0LA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE0LG_1LA1RF_1LG0RA_---1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_89 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE1RG_1RA1LF_0LE0LA_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_0RE1LG_1LA1RF_0RE0RA_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_90 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LD_0LE0LA_1RA0RF_0RG---_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RD_0RE0RA_1LA0LF_0LG---_0RC1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_91 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LC0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RC0LG_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_92 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LC1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RC1LG_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_93 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LC1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RC1LG_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_94 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LG---_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RG---_1RD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_95 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LG---_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RG---_1RD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_96 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LF_0LE0LA_1RA0RF_0LG---_1LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RF_0RE0RA_1LA0LF_0RG---_1RD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_97 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LE0LA_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RE0RA_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_98 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LE0LA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RE0RA_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_037_99 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LE0LA_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RE0RA_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
