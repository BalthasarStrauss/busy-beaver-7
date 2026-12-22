(* FAR7_003.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 3/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 33%uint63); (5%uint63, 32%uint63); (8%uint63, 33%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 40%uint63); (14%uint63, 41%uint63); (15%uint63, 42%uint63); (13%uint63, 33%uint63); (6%uint63, 18%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (22%uint63, 54%uint63); (24%uint63, 55%uint63); (25%uint63, 56%uint63); (6%uint63, 27%uint63); (21%uint63, 33%uint63); (6%uint63, 28%uint63); (23%uint63, 33%uint63); (26%uint63, 33%uint63); (6%uint63, 28%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (26%uint63, 33%uint63); (38%uint63, 31%uint63); (57%uint63, 44%uint63); (38%uint63, 36%uint63); (34%uint63, 32%uint63); (37%uint63, 33%uint63); (47%uint63, 32%uint63); (57%uint63, 44%uint63); (6%uint63, 39%uint63); (7%uint63, 35%uint63); (43%uint63, 42%uint63); (38%uint63, 50%uint63); (38%uint63, 51%uint63); (38%uint63, 53%uint63); (46%uint63, 33%uint63); (57%uint63, 44%uint63); (6%uint63, 48%uint63); (6%uint63, 58%uint63); (45%uint63, 33%uint63); (52%uint63, 42%uint63); (47%uint63, 32%uint63); (57%uint63, 44%uint63); (57%uint63, 44%uint63); (61%uint63, 33%uint63); (57%uint63, 44%uint63); (38%uint63, 53%uint63); (38%uint63, 53%uint63); (38%uint63, 53%uint63); (7%uint63, 49%uint63); (59%uint63, 56%uint63); (26%uint63, 33%uint63); (38%uint63, 53%uint63); (6%uint63, 63%uint63); (6%uint63, 48%uint63); (59%uint63, 56%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 6%uint63); (7%uint63, 19%uint63); (8%uint63, 20%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (15%uint63, 21%uint63); (4%uint63, 9%uint63); (4%uint63, 10%uint63); (28%uint63, 56%uint63); (29%uint63, 57%uint63); (30%uint63, 37%uint63); (34%uint63, 38%uint63); (35%uint63, 39%uint63); (36%uint63, 40%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (4%uint63, 14%uint63); (15%uint63, 22%uint63); (15%uint63, 23%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 49%uint63); (4%uint63, 51%uint63); (4%uint63, 24%uint63); (58%uint63, 40%uint63); (60%uint63, 40%uint63); (60%uint63, 40%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (59%uint63, 57%uint63); (4%uint63, 54%uint63); (61%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 55%uint63); (36%uint63, 40%uint63); (36%uint63, 40%uint63); (15%uint63, 62%uint63); (15%uint63, 62%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (50%uint63, 21%uint63); (4%uint63, 51%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 60%uint63); (7%uint63, 61%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 61%uint63); (11%uint63, 61%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 61%uint63); (13%uint63, 61%uint63); (18%uint63, 61%uint63); (19%uint63, 61%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 61%uint63); (44%uint63, 22%uint63); (47%uint63, 23%uint63); (49%uint63, 24%uint63); (51%uint63, 25%uint63); (53%uint63, 26%uint63); (55%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (46%uint63, 61%uint63); (48%uint63, 61%uint63); (50%uint63, 61%uint63); (52%uint63, 61%uint63); (54%uint63, 61%uint63); (56%uint63, 61%uint63); (56%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (4%uint63, 45%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (4%uint63, 45%uint63); (4%uint63, 30%uint63); (19%uint63, 61%uint63); (4%uint63, 37%uint63); (4%uint63, 31%uint63); (4%uint63, 38%uint63); (4%uint63, 32%uint63); (4%uint63, 39%uint63); (4%uint63, 33%uint63); (4%uint63, 41%uint63); (4%uint63, 34%uint63); (4%uint63, 42%uint63); (4%uint63, 35%uint63); (4%uint63, 42%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (4%uint63, 62%uint63); (44%uint63, 22%uint63); (44%uint63, 22%uint63); (40%uint63, 61%uint63); (43%uint63, 61%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (44%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (52%uint63, 27%uint63); (54%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (36%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 51%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 39%uint63); (42%uint63, 21%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (2%uint63, 30%uint63); (2%uint63, 60%uint63); (2%uint63, 31%uint63); (2%uint63, 61%uint63); (35%uint63, 21%uint63); (2%uint63, 62%uint63); (35%uint63, 21%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (25%uint63, 3%uint63); (26%uint63, 4%uint63); (27%uint63, 5%uint63); (45%uint63, 7%uint63); (15%uint63, 8%uint63); (46%uint63, 9%uint63); (32%uint63, 14%uint63); (48%uint63, 11%uint63); (16%uint63, 44%uint63); (48%uint63, 17%uint63); (33%uint63, 30%uint63); (34%uint63, 31%uint63); (25%uint63, 20%uint63); (15%uint63, 12%uint63); (15%uint63, 13%uint63); (48%uint63, 19%uint63); (27%uint63, 24%uint63); (48%uint63, 19%uint63); (26%uint63, 18%uint63); (61%uint63, 57%uint63); (62%uint63, 58%uint63); (62%uint63, 63%uint63); (45%uint63, 56%uint63); (28%uint63, 44%uint63); (29%uint63, 44%uint63); (35%uint63, 44%uint63); (15%uint63, 21%uint63); (15%uint63, 22%uint63); (25%uint63, 59%uint63); (25%uint63, 60%uint63); (51%uint63, 44%uint63); (52%uint63, 44%uint63); (53%uint63, 44%uint63); (15%uint63, 23%uint63); (27%uint63, 37%uint63); (45%uint63, 56%uint63); (34%uint63, 31%uint63); (34%uint63, 31%uint63); (34%uint63, 31%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (32%uint63, 47%uint63); (49%uint63, 44%uint63); (50%uint63, 44%uint63); (25%uint63, 54%uint63); (55%uint63, 44%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 38%uint63); (15%uint63, 39%uint63); (15%uint63, 40%uint63); (26%uint63, 36%uint63); (15%uint63, 43%uint63); (46%uint63, 9%uint63); (25%uint63, 60%uint63); (25%uint63, 60%uint63); (26%uint63, 18%uint63); (26%uint63, 18%uint63); (53%uint63, 44%uint63); (53%uint63, 44%uint63); (25%uint63, 60%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (22%uint63, 3%uint63); (23%uint63, 4%uint63); (28%uint63, 6%uint63); (14%uint63, 8%uint63); (46%uint63, 7%uint63); (47%uint63, 9%uint63); (24%uint63, 16%uint63); (49%uint63, 13%uint63); (15%uint63, 45%uint63); (25%uint63, 30%uint63); (26%uint63, 31%uint63); (49%uint63, 17%uint63); (14%uint63, 11%uint63); (14%uint63, 12%uint63); (22%uint63, 18%uint63); (49%uint63, 29%uint63); (23%uint63, 27%uint63); (61%uint63, 59%uint63); (62%uint63, 60%uint63); (62%uint63, 63%uint63); (32%uint63, 45%uint63); (33%uint63, 45%uint63); (39%uint63, 45%uint63); (40%uint63, 45%uint63); (41%uint63, 45%uint63); (28%uint63, 38%uint63); (34%uint63, 45%uint63); (49%uint63, 29%uint63); (22%uint63, 57%uint63); (22%uint63, 58%uint63); (14%uint63, 19%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (26%uint63, 31%uint63); (26%uint63, 31%uint63); (26%uint63, 31%uint63); (46%uint63, 52%uint63); (14%uint63, 35%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (23%uint63, 50%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (24%uint63, 51%uint63); (54%uint63, 45%uint63); (55%uint63, 45%uint63); (62%uint63, 63%uint63); (56%uint63, 45%uint63); (28%uint63, 53%uint63); (22%uint63, 42%uint63); (47%uint63, 9%uint63); (46%uint63, 52%uint63); (14%uint63, 43%uint63); (14%uint63, 44%uint63); (14%uint63, 48%uint63); (23%uint63, 27%uint63); (23%uint63, 27%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (41%uint63, 45%uint63); (41%uint63, 45%uint63); (22%uint63, 58%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_003_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LG_0RB1RF_1RB1RA_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RB0RG_0LB1LF_1LB1LA_0RC1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LC1LG_0LF0RF_0RG1RA_0LB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RC1RG_0RF0LF_0LG1LA_0RB1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0RA0RB_0LF0LG_0RF1RA_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0LA0LB_0RF0RG_0LF1LA_1LD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_03 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LB_1RE0LG_1RF1LA_0RG0LD_0LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RB_1LE0RG_1LF1RA_0LG0RD_0RB0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LD_1LE0RE_1RF0RG_1LC0RF_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RD_1RE0LE_1LF0LG_1RC0LF_0LA0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LD_1RE0LF_1RA1RC_1RA1LC_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RD_1LE0RF_1LA1LC_1LA1RC_0RD0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LB_1RE0RG_0LC0RF_1RD1RA_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RB_1LE0LG_0RC0LF_1LD1LA_1LB0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LD_1RE0LC_0RG0RD_1RD0LB_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RD_1LE0RC_0LG0LD_1LD0RB_1LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LB_0LG0RE_1RF1RC_0RG1LD_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RB_0RG0LE_1LF1LC_0LG1RD_0RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0RD_1RA0LB_1RF1RC_0RG0RF_1LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0LD_1LA0RB_1LF1LC_0LG0LF_1RB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RE0LC_0RF1RD_0LB0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LE0RC_0LF1LD_0RB0LG_---1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RE0LC_0RF1RD_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LE0RC_0LF1LD_0RB1LG_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_003_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LG_1RF1LA_1RD0RG_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RG_1LF1RA_1LD0LG_0RC0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_003_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LG_1RF1LD_1RD0RG_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RG_1LF1RD_1LD0LG_0RC0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RF_0RD0RA_0LG0LF_1RB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LF_0LD0LA_0RG0RF_1LB1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_15 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RE0RF_1RB0RD_0LG0LA_0LF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LE0LF_1LB0LD_0RG0RA_0RF0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_16 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LF_1RD0RG_0LB0LF_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RF_1LD0LG_0RB0RF_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LF_1RD0RG_0LB0LF_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RF_1LD0LG_0RB0RF_1RF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_18 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RE0LB_1RB1RF_0RG1RG_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LE0RB_1LB1LF_0LG1LG_1LD1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LB0LG_1LG0RF_1RC0RA_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1RB0RG_1RG0LF_1LC0LA_0RD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_20 : ~halts (TM_from_str "1RB---_1LC0RE_1RG0LD_0LE0LC_0RF0LG_1RC1LB_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LE_1LG0RD_0RE0RC_0LF0RG_1LC1RB_0LA1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0RE0RB_1LA1RD_1RB0RG_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_0LE0LB_1RA1LD_1LB0LG_1LE0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_22 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0RE0RB_1LA1RD_1RB0RG_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_0LE0LB_1RA1LD_1LB0LG_1LE0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_23 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_1RE0LC_1RB0LF_1RG0RA_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_1LE0RC_1LB0RF_1LG0LA_1LD0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_24 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_1LE1LG_1RF1RB_0LA0RE_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_1RE1RG_1LF1LB_0RA0LE_1RB0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_25 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_1LE1LG_1RF1RB_0LA0RE_1RG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_1RE1RG_1LF1LB_0RA0LE_1LG0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_26 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0RD_0RE1LB_1RA0LG_0RA0LF_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RE0LD_0LE1RB_1LA0RG_0LA0RF_0RC1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_27 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0RD_0RE1LB_1RA0LG_0RA1RB_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RE0LD_0LE1RB_1LA0RG_0LA1LB_0RC1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_28 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LB_1RA1LC_1LD0RG_1LE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0RE1RD_0RC1RB_1LA1RC_1RD0LG_1RE1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_29 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1LE1RB_1RC0LD_1RG1RD_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1RE1LB_1LC0RD_1LG1LD_0LE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_30 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LB_0RB1RD_0LG0RG_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_1LE0RB_0LB1LD_0RG0LG_0LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_31 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LB_0RB1RD_1RE0RG_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_1LE0RB_0LB1LD_1LE0LG_0LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_32 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0LE0LB_1RA1RB_0RG1RF_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_0RE0RB_1LA1LB_0LG1LF_0LE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_33 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0RC_1RE1LB_0LG0RB_0RA0LE_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0LC_1LE1RB_0RG0LB_0LA0RE_0RE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_34 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LB_0LF1RC_1RG0RD_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RB_0RF1LC_1LG0LD_1LA0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_35 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE0LC_0RF1LB_1RD1RG_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_0RE0RC_0LF1RB_1LD1LG_0LB1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_36 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LC_1RA0LB_1RG0LB_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_0RE1RC_1LA0RB_1LG0RB_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_37 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LC_1RC0LB_1RG0LB_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_0RE1RC_1LC0RB_1LG0RB_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_38 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LC_1RC0LB_1RG1LE_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_0RE1RC_1LC0RB_1LG1RE_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_39 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_0LE0RD_1RC0RA_1LG1RE_0LG1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_0RE0LD_1LC0LA_1RG1LE_0RG1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_40 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0RC_0LE0LG_1LB0LF_0RG0LD_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0LC_0RE0RG_1RB0RF_0LG0RD_1RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_41 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_0RE1LB_1LF0RA_1RB1RF_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RB_0LE1RB_1RF0LA_1LB1LF_0RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_42 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_0RE1LB_1RF0RA_1RB0LG_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RB_0LE1RB_1LF0LA_1LB0RG_0RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_43 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RD_1LF1LE_1LB0LB_1RG1RB_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LD_1RF1RE_1RB0RB_1LG1LB_0RA0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_44 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_1RE0LC_0RF1LF_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_1LE0RC_0LF1RF_0RB1LG_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_45 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_1RE0LC_0RF1RD_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_1LE0RC_0LF1LD_0RB1LG_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_46 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LC_0RE0LB_0LF0RF_1RA0LD_1RD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RC_0LE0RB_0RF0LF_1LA0RD_1LD1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_47 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0LD_0LE1LC_1RA0LB_0RA0RD_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0RF0RD_0RE1RC_1LA0RB_0LA0LD_1LF0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_48 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_0LE1LD_1LF0RA_1RB1RC_0RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_0RE1RD_1RF0LA_1LB1LC_0LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_49 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_0LE1LD_1LF0RF_1RB1RC_0RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_0RE1RD_1RF0LF_1LB1LC_0LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_50 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_1LE0RF_0LC0LB_1RD0LG_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_1RE0LF_0RC0RB_1LD0RG_0LC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_51 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_1LE1RG_0RE0LB_1RD0LC_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_1RE1LG_0LE0RB_1LD0RC_0LD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_52 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE1RD_0LF0LE_1RC0RA_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE1LD_0RF0RE_1LC0LA_0LB0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_53 : ~halts (TM_from_str "1RB---_1LC1LB_1LF0RD_0RF1RE_0RC1RE_1RG0LB_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RB_1RF0LD_0LF1LE_0LC1LE_1LG0RB_0LA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_54 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0LA0RE_1LF0RG_1RC1RG_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_0RA0LE_1RF0LG_1LC1LG_0LD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_55 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LB0RE_0RF0RG_1RA1LC_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RD_1LD0RB_1RB0LE_0LF0LG_1LA1RC_1LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_56 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LB0RE_0RF0RG_1RA1LG_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RD_1LD0RB_1RB0LE_0LF0LG_1LA1RG_1LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_57 : ~halts (TM_from_str "1RB---_1LC1LD_1RF0LD_0LE1LB_1LF1RC_1RG0RE_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RD_1LF0RD_0RE1RB_1RF1LC_1LG0LE_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_58 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0LB_1RA1LE_1RF0LF_1LB0RG_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RF_0LD0RB_1LA1RE_1LF0RF_1RB0LG_0LD0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_59 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_1RE1LC_1RG0RF_1LB0RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_1LE1RC_1LG0LF_1RB0LE_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_60 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RE0RC_1LC0RG_1RG0LF_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LE0LC_1RC0LG_1LG0RF_0LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_61 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1RE0RC_1RF0RD_1RA1LB_0LF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1LE0LC_1LF0LD_1LA1RB_0RF0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_62 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_0LE0RC_1LC1LD_1LC0RA_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1RG_1LF0RD_0RE0LC_1RC1RD_1RC0LA_0LD0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_63 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0RC_1LE0LB_1RD0LF_0LG0LE_1LD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LA_1LD0LC_1RE0RB_1LD0RF_0RG0RE_1RD1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_64 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0RC_1RE0RC_1LF1LG_0LG0LF_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LA_1LD0LC_1LE0LC_1RF1RG_0RG0RF_0RB0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_65 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1LD_0LB0LE_0LF0RA_1RG0LE_1RG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_0LD1RD_0RB0RE_0RF0LA_1LG0RE_1LG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_66 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LD_0RE1LF_0LB0RA_0LG0RB_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_1LD0RD_0LE1RF_0RB0LA_0RG0LB_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_67 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_0LC0RB_0RF0LE_1LG1RE_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_0RC0LB_0LF0RE_1RG1LE_1LG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_68 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_0LC0RB_1RF0LE_0RA0LG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_0RC0LB_1LF0RE_0LA0RG_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_69 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_0LC0RB_1RF0LE_0RA0LG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_0RC0LB_1LF0RE_0LA0RG_1LE0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_70 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_0LC0RG_1RF0LE_0RA0LD_1RE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_0RC0LG_1LF0RE_0LA0RD_1LE1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_71 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_1LE1RA_1LF0RF_1RG0RE_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_1RE1LA_1RF0LF_1LG0LE_0RD0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_72 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_1LE1RA_1LF0RF_1RG0RE_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_1RE1LA_1RF0LF_1LG0LE_1LB0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_73 : ~halts (TM_from_str "1RB---_1LC1RD_0RF1LD_1RE0LG_1RC0RF_0LA1RA_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_0LF1RD_1LE0RG_1LC0LF_0RA1LA_0RC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_74 : ~halts (TM_from_str "1RB---_1LC1RD_1LG0LD_1LE0RG_1RF0LB_1LA0RF_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1RG0RD_1RE0LG_1LF0RB_1RA0LF_1LD0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_75 : ~halts (TM_from_str "1RB---_1LC1RD_1RB1LD_1RE0LG_0LG0RF_0LF1RA_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1LB1RD_1LE0RG_0RG0LF_0RF1LA_0RC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_76 : ~halts (TM_from_str "1RB---_1LC1RD_1RB1LD_1RE0LG_1RC0RF_0LA1RA_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1LB1RD_1LE0RG_1LC0LF_0RA1LA_0RC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_77 : ~halts (TM_from_str "1RB---_1LC1RD_1RB1LD_1RE0LG_1RC0RF_0LC1RA_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1LB1RD_1LE0RG_1LC0LF_0RC1LA_0RC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_78 : ~halts (TM_from_str "1RB---_1LC1RD_1RB1LD_1RE0LG_1RC0RF_0LF1RA_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1LB1RD_1LE0RG_1LC0LF_0RF1LA_0RC1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_79 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_1LE0RA_0LC0LF_0RG0LG_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_1RE0LA_0RC0RF_0LG0RG_1LB0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_80 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LE0LF_1RD1RC_0RG0LE_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LE_0RG0RD_1RE0RF_1LD1LC_0LG0RE_1LF0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_81 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RA1LB_1LD0RF_1RG0LD_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_0LA1RB_1RD0LF_1LG0RD_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_82 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RA1LB_1LD0RF_1RG1RB_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_0LA1RB_1RD0LF_1LG1LB_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_83 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0LD_1LE0LF_0LF0LC_1RG0RA_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_0RF0RD_1RE0RF_0RF0RC_1LG0LA_1LE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_003_84 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0RD_1RC1LE_0LD0LC_0LG0RG_0LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_0LB0LD_1LC1RE_0RD0RC_0RG0LG_0RE1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_003_85 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0RD_1RC1LE_0LD0LC_1RB0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_0LB0LD_1LC1RE_0RD0RC_1LB0LG_0RE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_86 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_0LC0LB_0LF0LB_0RG0RA_1RE1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_1RE0RD_0RC0RB_0RF0RB_0LG0LA_1LE1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_87 : ~halts (TM_from_str "1RB---_1LC1RF_1LF0RD_0LB1RE_1RC0RG_1RE0LC_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_1RF0LD_0RB1LE_1LC0LG_1LE0RC_0LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_88 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0RD_0RA0RE_0RC1LF_1LG0LF_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LF_1LF0LD_0LA0LE_0LC1RF_1RG0RF_1LC0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_89 : ~halts (TM_from_str "1RB---_1LC1RG_0RF0RD_1RC1LE_0LD0LC_0LE1RA_0LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_0LF0LD_1LC1RE_0RD0RC_0RE1LA_0RF0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_90 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LB_1RF0RA_1RB1RD_0LE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RB_1LF0LA_1LB1LD_0RE1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_91 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LB_1RF0RA_1RB1RD_0LF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RB_1LF0LA_1LB1LD_0RF1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_92 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_0LE0RA_0LF1LF_1RF0LB_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_0RE0LA_0RF1RF_1LF0RB_1LD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_93 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LB_1RF1LE_0LF0LD_1LD0RA_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RB_1LF1RE_0RF0RD_1RD0LA_1LC1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_003_94 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0RB1LF_0LG1RC_0LE0LC_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_0LB1RF_0RG1LC_0RE0RC_0LD1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_003_95 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0RB1LF_1RB1RC_0LE0LC_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_0LB1RF_1LB1LC_0RE0RC_0LD1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_003_96 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0LD_1RE0RA_1LF1RF_1RB1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RB_0LD0RD_1LE0LA_1RF1LF_1LB1RG_0RF0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_97 : ~halts (TM_from_str "1RB---_1RC0LB_1LC0LD_0LE0LB_1RF0LE_1RF1RG_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RB_1RC0RD_0RE0RB_1LF0RE_1LF1LG_0LB0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_003_98 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1RF1LE_1LC0LE_1RC1RG_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_1LF1RE_1RC0RE_1LC1LG_1RB1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_003_99 : ~halts (TM_from_str "1RB---_1RC0LC_0LD1RG_0RF0LE_0LG1LD_1RB1RA_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_0RD1LG_0LF0RE_0RG1RD_1LB1LA_1RB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
