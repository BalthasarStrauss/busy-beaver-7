(* FAR7_038.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 38/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (14%uint63, 4%uint63); (3%uint63, 21%uint63); (16%uint63, 6%uint63); (5%uint63, 22%uint63); (63%uint63, 7%uint63); (18%uint63, 36%uint63); (23%uint63, 37%uint63); (26%uint63, 38%uint63); (27%uint63, 39%uint63); (53%uint63, 56%uint63); (54%uint63, 57%uint63); (55%uint63, 58%uint63); (55%uint63, 58%uint63); (62%uint63, 15%uint63); (17%uint63, 22%uint63); (62%uint63, 19%uint63); (63%uint63, 8%uint63); (63%uint63, 7%uint63); (20%uint63, 22%uint63); (63%uint63, 9%uint63); (24%uint63, 21%uint63); (25%uint63, 21%uint63); (63%uint63, 7%uint63); (28%uint63, 6%uint63); (29%uint63, 6%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (62%uint63, 30%uint63); (62%uint63, 32%uint63); (46%uint63, 22%uint63); (40%uint63, 6%uint63); (48%uint63, 22%uint63); (42%uint63, 6%uint63); (44%uint63, 6%uint63); (45%uint63, 6%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (62%uint63, 41%uint63); (50%uint63, 22%uint63); (62%uint63, 43%uint63); (51%uint63, 22%uint63); (62%uint63, 47%uint63); (62%uint63, 49%uint63); (63%uint63, 10%uint63); (52%uint63, 22%uint63); (63%uint63, 11%uint63); (52%uint63, 22%uint63); (63%uint63, 12%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 6%uint63); (61%uint63, 6%uint63); (62%uint63, 49%uint63); (62%uint63, 15%uint63); (62%uint63, 19%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (11%uint63, 3%uint63); (12%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 6%uint63); (25%uint63, 7%uint63); (28%uint63, 8%uint63); (41%uint63, 13%uint63); (9%uint63, 17%uint63); (9%uint63, 18%uint63); (9%uint63, 19%uint63); (9%uint63, 23%uint63); (46%uint63, 16%uint63); (9%uint63, 26%uint63); (9%uint63, 29%uint63); (46%uint63, 16%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (10%uint63, 22%uint63); (11%uint63, 32%uint63); (11%uint63, 33%uint63); (11%uint63, 38%uint63); (10%uint63, 24%uint63); (11%uint63, 40%uint63); (9%uint63, 31%uint63); (10%uint63, 27%uint63); (11%uint63, 44%uint63); (9%uint63, 43%uint63); (10%uint63, 30%uint63); (11%uint63, 48%uint63); (10%uint63, 34%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (11%uint63, 55%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (14%uint63, 52%uint63); (12%uint63, 37%uint63); (14%uint63, 53%uint63); (12%uint63, 39%uint63); (9%uint63, 51%uint63); (14%uint63, 54%uint63); (10%uint63, 45%uint63); (12%uint63, 42%uint63); (11%uint63, 55%uint63); (9%uint63, 51%uint63); (14%uint63, 54%uint63); (12%uint63, 47%uint63); (15%uint63, 56%uint63); (15%uint63, 57%uint63); (10%uint63, 45%uint63); (15%uint63, 58%uint63); (15%uint63, 59%uint63); (15%uint63, 59%uint63); (12%uint63, 47%uint63); (25%uint63, 60%uint63); (25%uint63, 61%uint63); (25%uint63, 62%uint63); (25%uint63, 62%uint63); (28%uint63, 63%uint63); (28%uint63, 63%uint63); (28%uint63, 63%uint63); (41%uint63, 13%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (15%uint63, 3%uint63); (11%uint63, 7%uint63); (20%uint63, 5%uint63); (21%uint63, 12%uint63); (8%uint63, 6%uint63); (10%uint63, 6%uint63); (33%uint63, 9%uint63); (32%uint63, 28%uint63); (37%uint63, 14%uint63); (20%uint63, 13%uint63); (17%uint63, 6%uint63); (21%uint63, 23%uint63); (44%uint63, 36%uint63); (15%uint63, 16%uint63); (58%uint63, 24%uint63); (39%uint63, 19%uint63); (21%uint63, 25%uint63); (51%uint63, 36%uint63); (15%uint63, 22%uint63); (20%uint63, 18%uint63); (58%uint63, 24%uint63); (27%uint63, 6%uint63); (10%uint63, 6%uint63); (31%uint63, 6%uint63); (21%uint63, 25%uint63); (49%uint63, 53%uint63); (34%uint63, 6%uint63); (21%uint63, 25%uint63); (21%uint63, 25%uint63); (57%uint63, 61%uint63); (20%uint63, 26%uint63); (15%uint63, 22%uint63); (39%uint63, 46%uint63); (21%uint63, 25%uint63); (50%uint63, 6%uint63); (15%uint63, 22%uint63); (21%uint63, 25%uint63); (15%uint63, 22%uint63); (58%uint63, 24%uint63); (58%uint63, 24%uint63); (58%uint63, 24%uint63); (58%uint63, 24%uint63); (20%uint63, 29%uint63); (58%uint63, 24%uint63); (51%uint63, 36%uint63); (57%uint63, 61%uint63); (58%uint63, 24%uint63); (15%uint63, 22%uint63); (39%uint63, 62%uint63); (20%uint63, 30%uint63); (57%uint63, 61%uint63); (63%uint63, 36%uint63); (58%uint63, 24%uint63); (57%uint63, 61%uint63); (21%uint63, 59%uint63); (15%uint63, 22%uint63); (20%uint63, 13%uint63); (47%uint63, 6%uint63); (21%uint63, 59%uint63); (63%uint63, 36%uint63); (51%uint63, 36%uint63); (20%uint63, 35%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (17%uint63, 7%uint63); (48%uint63, 4%uint63); (8%uint63, 13%uint63); (51%uint63, 6%uint63); (9%uint63, 16%uint63); (20%uint63, 11%uint63); (54%uint63, 10%uint63); (57%uint63, 12%uint63); (22%uint63, 31%uint63); (20%uint63, 19%uint63); (26%uint63, 34%uint63); (17%uint63, 15%uint63); (24%uint63, 40%uint63); (30%uint63, 44%uint63); (17%uint63, 21%uint63); (51%uint63, 14%uint63); (25%uint63, 53%uint63); (20%uint63, 28%uint63); (51%uint63, 18%uint63); (38%uint63, 58%uint63); (57%uint63, 23%uint63); (35%uint63, 34%uint63); (57%uint63, 33%uint63); (57%uint63, 39%uint63); (57%uint63, 27%uint63); (50%uint63, 34%uint63); (20%uint63, 45%uint63); (36%uint63, 53%uint63); (51%uint63, 29%uint63); (17%uint63, 56%uint63); (49%uint63, 53%uint63); (26%uint63, 34%uint63); (17%uint63, 56%uint63); (57%uint63, 41%uint63); (57%uint63, 60%uint63); (62%uint63, 58%uint63); (51%uint63, 32%uint63); (26%uint63, 34%uint63); (17%uint63, 37%uint63); (63%uint63, 34%uint63); (8%uint63, 13%uint63); (8%uint63, 13%uint63); (20%uint63, 19%uint63); (20%uint63, 45%uint63); (8%uint63, 13%uint63); (8%uint63, 13%uint63); (48%uint63, 42%uint63); (57%uint63, 60%uint63); (57%uint63, 55%uint63); (48%uint63, 43%uint63); (62%uint63, 58%uint63); (17%uint63, 52%uint63); (48%uint63, 46%uint63); (63%uint63, 34%uint63); (38%uint63, 58%uint63); (48%uint63, 47%uint63); (20%uint63, 19%uint63); (49%uint63, 53%uint63); (26%uint63, 34%uint63); (25%uint63, 53%uint63); (51%uint63, 59%uint63); (57%uint63, 55%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_038_00 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LE0LA_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RE0RA_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_01 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RG0RA_1RA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_02 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0LG0LA_1LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0RG0RA_1RA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_03 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0RG0LA_1LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0LG0RA_1RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_04 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_0RG0LA_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_0LG0RA_1RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_05 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_1RC0LA_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_1LC0RA_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_06 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1LF_1RC0LA_1LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1RF_1LC0RA_1RA0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_07 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE---_1RA1RF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE---_1LA1LF_0RG0RA_1RA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_08 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_0RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_09 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_10 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_11 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA0RF_0LC---_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA0LF_0RC---_1LF0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_14 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE0LA_1RA1RF_0LG---_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE0RA_1LA1LF_0RG---_1RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_15 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LG_0LE1RF_1RA1LD_---1LG_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RG_0RE1LF_1LA1RD_---1RG_1RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_038_16 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0RF_0LA0LC_1LC0LD_0RG1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0LF_0RA0RC_1RC0RD_0LG1LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_17 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LF_0LE0LA_1RA1LD_0LG---_0RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RF_0RE0RA_1LA1RD_0RG---_0LD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_18 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LF_0LE0LA_1RA1LD_0LG---_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RF_0RE0RA_1LA1RD_0RG---_1LA0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_19 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LF_0LE0LA_1RA1LD_1LG---_0RG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RF_0RE0RA_1LA1RD_1RG---_0LG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_20 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LG_0LE0LA_1RA1LD_0LE---_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RG_0RE0RA_1LA1RD_0RE---_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_21 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LG_0LE0LA_1RA1LD_0LE---_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RG_0RE0RA_1LA1RD_0RE---_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_22 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LG_0LE0LA_1RA1LD_0LE---_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RG_0RE0RA_1LA1RD_0RE---_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_23 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LG_0LE0LA_1RA1LD_0LE---_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RG_0RE0RA_1LA1RD_0RE---_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_24 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LC_0LE0LE_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RC_0RE0RE_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_25 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LC_0LE0RE_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RC_0RE0LE_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_26 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LC_0RE0LE_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RC_0LE0RE_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_27 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LC_0RE0RE_1RA1LF_0LE0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RC_0LE0LE_1LA1RF_0RE0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_28 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LD_1LA0LF_---0RD_0LC1RD_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RD_1RA0RF_---0LD_0RC1LD_1LA1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_29 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1LA_1RE0LC_---1RF_1RC0RC_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1RA_1LE0RC_---1LF_1LC0LC_1RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_30 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LD_1LA1LF_1RA1LF_0LD0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RD_1RA1RF_1LA1RF_0RD0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_31 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LD_1LA1RG_1RA1LF_0LD0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RD_1RA1LG_1LA1RF_0RD0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_32 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD0RA_0LE1LD_1RF0LD_0RG---_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1RB_1RD0LA_0RE1RD_1LF0RD_0LG---_0RE1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_33 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD0RA_0LE1RA_1RG0LF_0LE1LF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1RB_1RD0LA_0RE1LA_1LG0RF_0RE1RF_0LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_34 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RG_1LE0LB_1RF0LD_---0RA_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0LG_1RE0RB_1LF0RD_---0LA_0RA1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_35 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD---_0LE1LA_1RG0LF_1LD0RE_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD---_0RE1RA_1LG0RF_1RD0LE_0LA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_36 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RB_1LE0LB_1RF0LD_---0RA_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LB_1RE0RB_1LF0RD_---0LA_1RD0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_37 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LD_0LE0LA_1RA0RF_0RG---_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RD_0RE0RA_1LA0LF_0LG---_0RC1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_38 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LF_0LE0LA_1RA0RF_0LG---_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RF_0RE0RA_1LA0LF_0RG---_1RD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_39 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LF_0LE0LA_1RA0RF_0LG---_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RF_0RE0RA_1LA0LF_0RG---_1RD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_40 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA0RF_0LC---_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA0LF_0RC---_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_41 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA0RF_0LC---_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA0LF_0RC---_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_42 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA0RF_0LC---_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA0LF_0RC---_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_43 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA0RF_0LC---_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA0LF_0RC---_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_44 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA0RF_0LC---_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA0LF_0RC---_1LF0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_45 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0LG_0LE0LA_1RA1RF_0LG---_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0RG_0RE0RA_1LA1LF_0RG---_1RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_46 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RB_1LA0LG_1RF0LC_---0RA_0RC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LB_1RA0RG_1LF0RC_---0LA_0LC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_47 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LD_1LA1LG_1RA1RF_0LD---_0LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RD_1RA1RG_1LA1LF_0RD---_0RD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_48 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LD_1LA1RG_1RA1LF_0LD0LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RD_1RA1LG_1LA1RF_0RD0RA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_49 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LF_1LE0RG_0RC0LF_1LC0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RF_1RE0LG_0LC0RF_1RC0RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_50 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LF_1LE0RG_0RC1LB_1LC0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RF_1RE0LG_0LC1RB_1RC0RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_51 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LF_1LE0RG_0RE1LB_1LC0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RF_1RE0LG_0LE1RB_1RC0RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_52 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1LA1LC_1RG1RF_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1RA1RC_1LG1LF_1LG0RD_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_53 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RF_1LA0LE_1RG0LC_1RC---_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LF_1RA0RE_1LG0RC_1LC---_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_54 : ~halts (TM_from_str "1RB0RE_0RC1RE_1RD0RF_1LE0LF_1RA0LD_0LE0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LE_1LD0LF_1RE0RF_1LA0RD_0RE0LG_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_55 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA0RF_0LC---_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA0LF_0RC---_1RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_56 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_0LC---_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_0RC---_1RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_57 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_0LG---_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_0RG---_1RA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_58 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_0LG---_1LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_0RG---_1RA1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_59 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_1RB---_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_1LB---_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_60 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_1RB---_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_1LB---_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_61 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_1RB---_1LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_1LB---_1RG0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_62 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LG_0LE0LA_1RA1LD_1RB---_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RG_0RE0RA_1LA1RD_1LB---_1RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_038_63 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LC1LD_0RE0LF_1RA1RE_1RE0LD_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RC1RD_0LE0RF_1LA1LE_1LE0RD_---1RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_64 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LA_0LE1RG_1RC0RF_0LG---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RA_0RE1LG_1LC0LF_0RG---_0RC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_65 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_0LE0LE_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_0RE0RE_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_66 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_0LE0RE_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_0RE0LE_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_67 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_0RE0LE_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_0LE0RE_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_68 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_0RE0RE_1RA1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_0LE0LE_1LA1RF_0RE0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_69 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LD_1LA---_1RA1LF_0LE0LA_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RD_1RA---_1LA1RF_0RE0RA_1LB1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_70 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD0LD_1LA1LF_1RA1LF_0LD0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD0RD_1RA1RF_1LA1RF_0RD0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_71 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LB_1RE1LF_1RA0RF_0RG0LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD1RB_1LE1RF_1LA0LF_0LG0RD_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_72 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RA0LD_1RA1LD_1RF0LE_0RG---_0RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RB0RC_1LA0RD_1LA1RD_1LF0RE_0LG---_0LC1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_73 : ~halts (TM_from_str "1RB0RE_1LC---_0LA0LD_1LE0RB_1RF0LC_1RG1RE_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC---_0RA0RD_1RE0LB_1LF0RC_1LG1LE_1LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_74 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0LD_1RE1LF_0RF0LF_0RG0LC_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC---_1LD0RD_1LE1RF_0LF0RF_0LG0RC_1RB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_75 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0RD_1RC1LE_0LD0LC_0RG1RG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC---_1LF0LD_1LC1RE_0RD0RC_0LG1LG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_76 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LD1LC_1RA0LG_1RF---_0RC1RD_1LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RA_0RD1RC_1LA0RG_1LF---_0LC1LD_1RF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_77 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LE1LD_1RA0LB_0RD1RF_1RG---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RA_0RE1RD_1LA0RB_0LD1LF_1LG---_0RB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_78 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LB_1RA0LC_0RD0RF_1RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RB_1LA0RC_0LD0LF_1LB1LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_79 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LB_1RA0LC_0RD1RF_1RB1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RB_1LA0RC_0LD1LF_1LB1LG_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_80 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LB_1RA0RD_0LG1RF_1RC1RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RB_1LA0LD_0RG1LF_1LC1LE_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_81 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LE1LD_1LA0RA_1RF0RD_1RG---_0RB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_0RE1RD_1RA0LA_1LF0LD_1LG---_0LB1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_82 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_1LA1RB_0RF0RG_1RD---_0RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_1RA1LB_0LF0LG_1LD---_0LA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_038_83 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1RD_---1LB_1RF0RC_1RG0LE_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1LD_---1RB_1LF0LC_1LG0RE_0LA0RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_84 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1RD_---1LE_1RG0LF_1LB0RC_0RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1LD_---1RE_1LG0RF_1RB0LC_0LF0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_85 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1LD_1LB1LF_---1RF_0RG1LA_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1RD_1RB1RF_---1LF_0LG1RA_1LB1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_038_86 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RC0LE_1RA0RF_1RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LC0RE_1LA0LF_1LG---_0LA1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_038_87 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RD0LE_1RA0RF_1RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LD0RE_1LA0LF_1LG---_0LA1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_88 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD1LB_1LF1RA_0RG1RF_0RC1LA_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD1RB_1RF1LA_0LG1LF_0LC1RA_---1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_038_89 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD1LB_1LF1RA_1RG1RF_0RC1LA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD1RB_1RF1LA_1LG1LF_0LC1RA_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_90 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1LD_1LB0RG_1LF1RE_---0LB_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1RD_1RB0LG_1RF1LE_---0RB_0LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_91 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA1LD_1LB1LF_1LE1RF_0RG0RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RD_1LA1RD_1RB1RF_1RE1LF_0LG0LC_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_92 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_1LB1LG_0RG0RF_1RA---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_1RB1RG_0LG0LF_1LA---_0RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_93 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA1LD_0LB1LB_0RF1RD_0RC1RG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA1RD_0RB1RB_0LF1LD_0LC1LG_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_94 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD0LB_0LE0RC_1RA0RF_0LC0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD0RB_0RE0LC_1LA0LF_0RC0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_95 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA0RD_1RC1LE_0LD0RF_---1LG_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA0LD_1LC1RE_0RD0LF_---1RG_0RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_96 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA0RD_1RC1LE_0LD0RF_---1LG_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA0LD_1LC1RE_0RD0LF_---1RG_0RC0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_038_97 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RF0LD_0LE0LC_0LB0RG_0RA0RC_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LF0RD_0RE0RC_0RB0LG_0LA0LC_1RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_98 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1LD_1RA1LB_1RF0RC_1RA---_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1RD_1LA1RB_1LF0LC_1LA---_0RE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_038_99 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE1LD_1RA1LB_1RF0RC_1RA---_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE1RD_1LA1RB_1LF0LC_1LA---_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
