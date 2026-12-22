(* FAR7_051.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 51/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 4%uint63); (22%uint63, 5%uint63); (9%uint63, 6%uint63); (7%uint63, 39%uint63); (10%uint63, 11%uint63); (24%uint63, 47%uint63); (26%uint63, 48%uint63); (28%uint63, 49%uint63); (30%uint63, 50%uint63); (12%uint63, 13%uint63); (32%uint63, 51%uint63); (14%uint63, 15%uint63); (34%uint63, 52%uint63); (16%uint63, 17%uint63); (36%uint63, 53%uint63); (18%uint63, 19%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (7%uint63, 40%uint63); (22%uint63, 25%uint63); (7%uint63, 41%uint63); (22%uint63, 27%uint63); (7%uint63, 42%uint63); (22%uint63, 29%uint63); (7%uint63, 43%uint63); (22%uint63, 31%uint63); (7%uint63, 44%uint63); (22%uint63, 33%uint63); (7%uint63, 45%uint63); (22%uint63, 35%uint63); (7%uint63, 46%uint63); (22%uint63, 37%uint63); (7%uint63, 46%uint63); (22%uint63, 37%uint63); (8%uint63, 55%uint63); (8%uint63, 56%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (8%uint63, 61%uint63); (8%uint63, 61%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (33%uint63, 21%uint63); (35%uint63, 22%uint63); (37%uint63, 23%uint63); (44%uint63, 24%uint63); (46%uint63, 25%uint63); (48%uint63, 26%uint63); (50%uint63, 27%uint63); (52%uint63, 28%uint63); (53%uint63, 29%uint63); (53%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (12%uint63, 43%uint63); (12%uint63, 45%uint63); (12%uint63, 47%uint63); (12%uint63, 49%uint63); (12%uint63, 51%uint63); (12%uint63, 51%uint63); (34%uint63, 60%uint63); (36%uint63, 62%uint63); (38%uint63, 62%uint63); (33%uint63, 21%uint63); (37%uint63, 23%uint63); (33%uint63, 21%uint63); (37%uint63, 23%uint63); (33%uint63, 21%uint63); (37%uint63, 23%uint63); (37%uint63, 23%uint63); (37%uint63, 23%uint63); (37%uint63, 23%uint63); (37%uint63, 23%uint63); (39%uint63, 62%uint63); (33%uint63, 21%uint63); (40%uint63, 62%uint63); (33%uint63, 21%uint63); (41%uint63, 62%uint63); (33%uint63, 21%uint63); (42%uint63, 62%uint63); (33%uint63, 21%uint63); (42%uint63, 62%uint63); (33%uint63, 21%uint63); (33%uint63, 21%uint63); (44%uint63, 61%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (54%uint63, 4%uint63); (12%uint63, 43%uint63); (55%uint63, 4%uint63); (12%uint63, 43%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 4%uint63); (5%uint63, 60%uint63); (18%uint63, 8%uint63); (6%uint63, 61%uint63); (7%uint63, 15%uint63); (9%uint63, 16%uint63); (34%uint63, 11%uint63); (10%uint63, 62%uint63); (46%uint63, 12%uint63); (17%uint63, 37%uint63); (13%uint63, 62%uint63); (14%uint63, 62%uint63); (50%uint63, 44%uint63); (52%uint63, 45%uint63); (24%uint63, 61%uint63); (25%uint63, 61%uint63); (46%uint63, 38%uint63); (18%uint63, 8%uint63); (46%uint63, 39%uint63); (46%uint63, 40%uint63); (46%uint63, 41%uint63); (46%uint63, 42%uint63); (46%uint63, 43%uint63); (19%uint63, 16%uint63); (20%uint63, 16%uint63); (21%uint63, 16%uint63); (22%uint63, 16%uint63); (23%uint63, 16%uint63); (52%uint63, 47%uint63); (52%uint63, 48%uint63); (52%uint63, 49%uint63); (52%uint63, 49%uint63); (46%uint63, 43%uint63); (18%uint63, 8%uint63); (33%uint63, 16%uint63); (33%uint63, 16%uint63); (26%uint63, 61%uint63); (51%uint63, 62%uint63); (29%uint63, 62%uint63); (30%uint63, 62%uint63); (31%uint63, 62%uint63); (32%uint63, 62%uint63); (32%uint63, 62%uint63); (27%uint63, 61%uint63); (28%uint63, 61%uint63); (18%uint63, 8%uint63); (35%uint63, 61%uint63); (36%uint63, 61%uint63); (36%uint63, 61%uint63); (46%uint63, 38%uint63); (52%uint63, 45%uint63); (46%uint63, 38%uint63); (46%uint63, 38%uint63); (55%uint63, 15%uint63); (34%uint63, 11%uint63); (58%uint63, 15%uint63); (59%uint63, 15%uint63); (34%uint63, 11%uint63); (34%uint63, 11%uint63); (54%uint63, 60%uint63); (56%uint63, 60%uint63); (57%uint63, 60%uint63); (46%uint63, 38%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 4%uint63); (3%uint63, 56%uint63); (7%uint63, 13%uint63); (6%uint63, 57%uint63); (26%uint63, 8%uint63); (10%uint63, 16%uint63); (42%uint63, 11%uint63); (9%uint63, 59%uint63); (24%uint63, 25%uint63); (51%uint63, 14%uint63); (12%uint63, 60%uint63); (44%uint63, 27%uint63); (17%uint63, 57%uint63); (15%uint63, 60%uint63); (50%uint63, 28%uint63); (18%uint63, 57%uint63); (29%uint63, 16%uint63); (30%uint63, 16%uint63); (31%uint63, 16%uint63); (32%uint63, 16%uint63); (33%uint63, 16%uint63); (41%uint63, 16%uint63); (41%uint63, 16%uint63); (51%uint63, 43%uint63); (19%uint63, 57%uint63); (26%uint63, 63%uint63); (20%uint63, 57%uint63); (21%uint63, 57%uint63); (51%uint63, 45%uint63); (51%uint63, 46%uint63); (51%uint63, 47%uint63); (51%uint63, 48%uint63); (51%uint63, 49%uint63); (50%uint63, 38%uint63); (50%uint63, 39%uint63); (50%uint63, 40%uint63); (50%uint63, 40%uint63); (22%uint63, 57%uint63); (23%uint63, 57%uint63); (23%uint63, 57%uint63); (51%uint63, 49%uint63); (26%uint63, 63%uint63); (52%uint63, 60%uint63); (51%uint63, 43%uint63); (34%uint63, 60%uint63); (35%uint63, 60%uint63); (36%uint63, 60%uint63); (37%uint63, 60%uint63); (37%uint63, 60%uint63); (51%uint63, 43%uint63); (26%uint63, 63%uint63); (50%uint63, 28%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (53%uint63, 56%uint63); (54%uint63, 56%uint63); (24%uint63, 25%uint63); (55%uint63, 56%uint63); (62%uint63, 56%uint63); (24%uint63, 25%uint63); (7%uint63, 13%uint63); (58%uint63, 59%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_051_00 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LF0RD_1RB1RE_1LG1RF_0RE0LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RF0LD_1LB1LE_1RG1LF_0LE0RA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_01 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_0LB1RE_1RC0RF_1RG1LD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_0RB1LE_1LC0LF_1LG1RD_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_02 : ~halts (TM_from_str "1RB1LB_1LA1RC_1RA0LD_1RG1LE_0LD0LF_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA1LC_1LA0RD_1LG1RE_0RD0RF_0LC0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_03 : ~halts (TM_from_str "1RB1LB_1LB0RC_0RE0LD_0LC1RG_1RF---_1RG0RA_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RB0LC_0LE0RD_0RC1LG_1LF---_1LG0LA_1RD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_051_04 : ~halts (TM_from_str "1RB1LB_1LB1LC_1RD1LF_1RE0RD_1RF---_1RA0LG_0LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RB1RC_1LD1RF_1LE0LD_1LF---_1LA0RG_0RF0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_05 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LF1LD_1RE0RA_---1RA_1RF0RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0RA_1RF1RD_1LE0LA_---1LA_1LF0LG_0LD1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_051_06 : ~halts (TM_from_str "1RB1LB_1LC0LC_1RD1LB_1RF1RE_---0RB_0RA0RG_0RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0RC_1LD1RB_1LF1LE_---0LB_0LA0LG_0LB0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_07 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RE1RA_1LE0LA_0LC0RF_1RB0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0RD_1LE1LA_1RE0RA_0RC0LF_1LB0LG_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_08 : ~halts (TM_from_str "1RB1LB_1LC0LE_0RE1RD_0RG1RC_1LF1LE_0LA0RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0RE_0LE1LD_0LG1LC_1RF1RE_0RA0LC_---0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LD0LB_1RE1LB_0RF---_1RA1RG_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RD0RB_1LE1RB_0LF---_1LA1LG_1LC0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_10 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE0LD_0LB0RD_1LD1RF_1RG---_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE0RD_0RB0LD_1RD1LF_1LG---_1LA0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LA0LB_0LC1RE_1RF1RA_---0RG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LD_1RA0RB_0RC1LE_1LF1LA_---0LG_1LC0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LA0LC_1LC0RE_1RF1LA_1RC0RG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LD_1RA0RC_1RC0LE_1LF1RA_1LC0LG_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RE1LA_0RF1RA_0LC0LE_1RE1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LD_1LE1RA_0LF1LA_0RC0RE_1LE1LG_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_14 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LA0LD_1LA1LC_0RC1RF_1RG0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RA0RD_1RA1RC_0LC1LF_1LG0LF_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_15 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LB_1LA1LD_1RF0LD_---0RG_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RB_1RA1RD_1LF0RD_---0LG_0LA0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_16 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_0RD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_0LD0LG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_17 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_0RD1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_0LD1LG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_18 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_0RD1RG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_0LD1LG_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_19 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_1RA0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_1LA0LG_---1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_20 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_1RA1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_1LA1LG_---0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF0RA_1RA1RG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF0LA_1LA1LG_---0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF1LF_0RD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF1RF_0LD0LG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0LC_1LA0RA_1RF1LF_0RD1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0RC_1RA0LA_1LF1RF_0LD1LG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_24 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA0LD_0LB0RA_1RG1RF_1RA0LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA0RD_0RB0LA_1LG1LF_1LA0RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_25 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA0RB_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA0LB_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_26 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA0RC_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA0LC_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_27 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA0RD_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA0LD_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_28 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA0RE_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA0LE_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_29 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA0RE_1RF1RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA0LE_1LF1LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_30 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LA_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RA_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_31 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LB_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RB_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_32 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LC_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RC_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_33 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LD_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RD_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_34 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LE_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RE_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_35 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1LG_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1RG_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_36 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1RC_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1LC_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_37 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LG0LD_1LA1RD_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RG0RD_1RA1LD_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_38 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LC1LA_1RF1RC_0RG1LD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RC1RA_1LF1LC_0LG1RD_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_051_39 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RD0RA_1LA0LD_0RA0RF_1RG1LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LD0LA_1RA0RD_0LA0LF_1LG1RA_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_051_40 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RD0RA_1LA0LD_1LF0RG_0RC---_1RF1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LD0LA_1RA0RD_1RF0LG_0LC---_1LF1RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_41 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_1RE1LA_1RC0LE_---0RG_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_1LE1RA_1LC0RE_---0LG_1LC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_42 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0RC_0LE0RG_1LA1RC_1RG0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0LC_0RE0LG_1RA1LC_1LG0RC_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_43 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LG1LD_1RE0LG_1RC1RA_---0RD_0LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RG1RD_1LE0RG_1LC1LA_---0LD_0RA0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_44 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LD1LB_1RE0LA_0RF0RD_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RD1RB_1LE0RA_0LF0LD_0RB1LG_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_45 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LF0RD_0RA1RE_0RC0LE_1LA0LC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RF0LD_0LA1LE_0LC0RE_1RA0RC_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_46 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LF0RD_0RA1RE_0RC0LE_1LA0LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RF0LD_0LA1LE_0LC0RE_1RA0RC_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_47 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LF0RD_1LC1RE_0RC0LE_1LA0LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RF0LD_1RC1LE_0LC0RE_1RA0RC_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_48 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF1LD_0RE0LA_1RG0LB_---0RE_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC0LG_1LF1RD_0LE0RA_1LG0RB_---0LE_1LC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_49 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RE1LD_0RA1RG_0RF1RF_1RD0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RA_1LE1RD_0LA1LG_0LF1LF_1LD0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_50 : ~halts (TM_from_str "1RB1LB_1LC1LB_1RE1LD_0RA1RG_0RF1RF_1RD0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RB_1LE1RD_0LA1LG_0LF1LF_1LD0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_51 : ~halts (TM_from_str "1RB1LB_1LC1LC_1RE1LD_0RA1RG_0RF1RF_1RD0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RC_1LE1RD_0LA1LG_0LF1LF_1LD0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_52 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LG0LD_1LA1RE_1RF0RE_---0RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RD_1RG0RD_1RA1LE_1LF0LE_---0LG_1LB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_53 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RD0LD_0LB0RE_0RE1RF_0RA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RD_1LD0RD_0RB0LE_0LE1LF_0LA0LG_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_54 : ~halts (TM_from_str "1RB1LB_1LC1LF_1LD0LB_1RE0RA_1RG0RF_1LB0RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1RF_1RD0RB_1LE0LA_1LG0LF_1RB0LE_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_55 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RA0LD_1RE1LG_1RF---_0RC0RE_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1LC_1LA0RD_1LE1RG_1LF---_0LC0LE_0RD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_56 : ~halts (TM_from_str "1RB1LB_1LC1RD_1RG0RD_0RC0LE_1LF0RE_0LB1LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1LD_1LG0LD_0LC0RE_1RF0LE_0RB1RA_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_57 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LA0RD_1RA1RE_0RB1RG_0LC0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RA0LD_1LA1LE_0LB1LG_0RC0LF_---0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_58 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LA0RD_1RA1RE_0RB1RG_0LC0RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RA0LD_1LA1LE_0LB1LG_0RC0LF_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_59 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD0RG_0RA0RE_1RD1LF_0LE0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD0LG_0LA0LE_1LD1RF_0RE0RD_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_60 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD1RG_0RA0RE_1RD1LF_0LE0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD1LG_0LA0LE_1LD1RF_0RE0RD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_61 : ~halts (TM_from_str "1RB1LB_1RC0LD_0RD1LB_1LE0RG_0LF0RF_1RE0LA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_0LD1RB_1RE0LG_0RF0LF_1LE0RA_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_62 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RE_1RF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB0LE_1LF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_63 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RG_1RF1LE_0LD0LF_0RA0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB0LG_1LF1RE_0RD0RF_0LA0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_64 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RG_1RF1LE_1RA0LF_0RA0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB0LG_1LF1RE_1LA0RF_0LA0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_051_65 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0LA0LE_1LD1RG_0RD0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0RA0RE_1RD1LG_0LD0LG_0LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_66 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0LF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0RF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_67 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0LF1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0RF1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_68 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0RC1LE_0LD0LF_0RA0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0LC1RE_0RD0RF_0LA0LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_69 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0RC1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0LC1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_70 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0RC1LE_1RA0LF_0RA0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0LC1RE_1LA0RF_0LA0LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_71 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_0RC1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_0LC1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_72 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1LB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1RB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_73 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1LB1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1RB1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_74 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1RB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1LB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_75 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1RB1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1LB1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_76 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1RF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1LF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_77 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RF_1RF1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LF_1LF1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_78 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RG_1RF1LE_0LD0LF_0RA0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LG_1LF1RE_0RD0RF_0LA0LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_79 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RG_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LG_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_80 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RG_1RF1LE_1RA0LF_0RA0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LG_1LF1RE_1LA0RF_0LA0LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_81 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1RG_1RF1LE_1RA0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1LG_1LF1RE_1LA0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_051_82 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD0RC_1LA1LE_0RF0LC_---1RG_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD0LC_1RA1RE_0LF0RC_---1LG_0LA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_83 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD0RE_1RF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD0LE_1LF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_84 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD0RG_1RF1LE_0LD0LF_0RA0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD0LG_1LF1RE_0RD0RF_0LA0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_85 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD0RG_1RF1LE_1RA0LF_0RA0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD0LG_1LF1RE_1LA0RF_0LA0LD_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_86 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_0LF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_0RF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_87 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_0LF1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_0RF1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_88 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1LB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1RB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_89 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1LB1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1RB1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_90 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_91 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RB1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LB1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_92 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_93 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RF1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LF1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_94 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RG1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LG1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_95 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RF_1RG1LE_1RA0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LF_1LG1RE_1LA0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_96 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RG_1RF1LE_0LD0LF_0RA0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LG_1LF1RE_0RD0RF_0LA0LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_97 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RG_1RF1LE_1RA0LF_0RA0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LG_1LF1RE_1LA0RF_0LA0LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_98 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD1RB_1RE0LF_1LD0RG_1LB1LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD1LB_1LE0RF_1RD0LG_1RB1RC_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_051_99 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RG_0RA0RE_1RD1LF_0LE0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LG_0LA0LE_1LD1RF_0RE0RD_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
