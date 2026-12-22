(* FAR7_055.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 55/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (14%uint63, 3%uint63); (15%uint63, 4%uint63); (16%uint63, 5%uint63); (19%uint63, 6%uint63); (22%uint63, 7%uint63); (23%uint63, 8%uint63); (24%uint63, 9%uint63); (25%uint63, 10%uint63); (25%uint63, 10%uint63); (11%uint63, 13%uint63); (11%uint63, 17%uint63); (12%uint63, 37%uint63); (11%uint63, 18%uint63); (11%uint63, 20%uint63); (11%uint63, 21%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (11%uint63, 26%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 44%uint63); (12%uint63, 46%uint63); (12%uint63, 49%uint63); (12%uint63, 49%uint63); (19%uint63, 54%uint63); (19%uint63, 56%uint63); (19%uint63, 57%uint63); (19%uint63, 61%uint63); (24%uint63, 51%uint63); (19%uint63, 61%uint63); (24%uint63, 51%uint63); (14%uint63, 53%uint63); (16%uint63, 30%uint63); (14%uint63, 59%uint63); (14%uint63, 60%uint63); (14%uint63, 62%uint63); (14%uint63, 63%uint63); (16%uint63, 31%uint63); (14%uint63, 63%uint63); (16%uint63, 32%uint63); (14%uint63, 63%uint63); (16%uint63, 33%uint63); (16%uint63, 35%uint63); (14%uint63, 63%uint63); (16%uint63, 35%uint63); (25%uint63, 10%uint63); (23%uint63, 34%uint63); (15%uint63, 38%uint63); (22%uint63, 52%uint63); (23%uint63, 36%uint63); (22%uint63, 55%uint63); (22%uint63, 58%uint63); (23%uint63, 36%uint63); (15%uint63, 43%uint63); (15%uint63, 45%uint63); (22%uint63, 58%uint63); (15%uint63, 47%uint63); (15%uint63, 48%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 4%uint63); (2%uint63, 6%uint63); (3%uint63, 7%uint63); (5%uint63, 10%uint63); (9%uint63, 27%uint63); (8%uint63, 19%uint63); (11%uint63, 28%uint63); (17%uint63, 46%uint63); (15%uint63, 23%uint63); (12%uint63, 37%uint63); (20%uint63, 47%uint63); (14%uint63, 39%uint63); (13%uint63, 43%uint63); (25%uint63, 24%uint63); (16%uint63, 44%uint63); (18%uint63, 45%uint63); (40%uint63, 33%uint63); (21%uint63, 39%uint63); (26%uint63, 56%uint63); (34%uint63, 47%uint63); (29%uint63, 39%uint63); (22%uint63, 44%uint63); (52%uint63, 51%uint63); (48%uint63, 47%uint63); (20%uint63, 47%uint63); (30%uint63, 19%uint63); (41%uint63, 56%uint63); (62%uint63, 27%uint63); (62%uint63, 27%uint63); (38%uint63, 44%uint63); (49%uint63, 23%uint63); (61%uint63, 44%uint63); (61%uint63, 44%uint63); (20%uint63, 47%uint63); (50%uint63, 39%uint63); (31%uint63, 39%uint63); (32%uint63, 39%uint63); (35%uint63, 28%uint63); (52%uint63, 51%uint63); (36%uint63, 28%uint63); (42%uint63, 19%uint63); (55%uint63, 56%uint63); (60%uint63, 23%uint63); (17%uint63, 46%uint63); (17%uint63, 46%uint63); (48%uint63, 47%uint63); (62%uint63, 27%uint63); (62%uint63, 27%uint63); (58%uint63, 39%uint63); (18%uint63, 45%uint63); (54%uint63, 44%uint63); (20%uint63, 47%uint63); (57%uint63, 19%uint63); (25%uint63, 24%uint63); (52%uint63, 51%uint63); (55%uint63, 56%uint63); (48%uint63, 47%uint63); (60%uint63, 23%uint63); (54%uint63, 44%uint63); (25%uint63, 24%uint63); (18%uint63, 45%uint63); (40%uint63, 33%uint63); (12%uint63, 37%uint63); (32%uint63, 39%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (22%uint63, 5%uint63); (8%uint63, 4%uint63); (9%uint63, 6%uint63); (7%uint63, 39%uint63); (10%uint63, 11%uint63); (24%uint63, 47%uint63); (26%uint63, 48%uint63); (29%uint63, 49%uint63); (31%uint63, 50%uint63); (12%uint63, 13%uint63); (33%uint63, 51%uint63); (14%uint63, 15%uint63); (35%uint63, 52%uint63); (16%uint63, 17%uint63); (37%uint63, 53%uint63); (18%uint63, 19%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (7%uint63, 40%uint63); (22%uint63, 25%uint63); (7%uint63, 41%uint63); (22%uint63, 27%uint63); (7%uint63, 42%uint63); (7%uint63, 43%uint63); (22%uint63, 28%uint63); (7%uint63, 44%uint63); (22%uint63, 30%uint63); (7%uint63, 45%uint63); (22%uint63, 32%uint63); (7%uint63, 46%uint63); (22%uint63, 34%uint63); (7%uint63, 46%uint63); (22%uint63, 36%uint63); (22%uint63, 36%uint63); (8%uint63, 55%uint63); (8%uint63, 56%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (8%uint63, 61%uint63); (8%uint63, 61%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 10%uint63); (7%uint63, 15%uint63); (8%uint63, 13%uint63); (17%uint63, 6%uint63); (9%uint63, 18%uint63); (25%uint63, 23%uint63); (20%uint63, 11%uint63); (30%uint63, 28%uint63); (14%uint63, 38%uint63); (12%uint63, 44%uint63); (37%uint63, 33%uint63); (7%uint63, 15%uint63); (16%uint63, 45%uint63); (26%uint63, 38%uint63); (53%uint63, 22%uint63); (17%uint63, 21%uint63); (34%uint63, 38%uint63); (61%uint63, 62%uint63); (17%uint63, 24%uint63); (9%uint63, 43%uint63); (19%uint63, 44%uint63); (7%uint63, 15%uint63); (9%uint63, 55%uint63); (41%uint63, 27%uint63); (36%uint63, 45%uint63); (35%uint63, 44%uint63); (7%uint63, 15%uint63); (50%uint63, 44%uint63); (41%uint63, 29%uint63); (51%uint63, 44%uint63); (39%uint63, 45%uint63); (7%uint63, 15%uint63); (52%uint63, 45%uint63); (37%uint63, 33%uint63); (53%uint63, 40%uint63); (41%uint63, 31%uint63); (32%uint63, 38%uint63); (53%uint63, 57%uint63); (46%uint63, 44%uint63); (17%uint63, 47%uint63); (61%uint63, 62%uint63); (34%uint63, 38%uint63); (48%uint63, 38%uint63); (7%uint63, 15%uint63); (61%uint63, 62%uint63); (9%uint63, 55%uint63); (63%uint63, 45%uint63); (51%uint63, 44%uint63); (37%uint63, 33%uint63); (37%uint63, 33%uint63); (53%uint63, 56%uint63); (17%uint63, 59%uint63); (39%uint63, 45%uint63); (34%uint63, 38%uint63); (46%uint63, 44%uint63); (42%uint63, 44%uint63); (61%uint63, 62%uint63); (9%uint63, 55%uint63); (46%uint63, 44%uint63); (41%uint63, 49%uint63); (7%uint63, 15%uint63); (53%uint63, 60%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 12%uint63); (7%uint63, 17%uint63); (11%uint63, 14%uint63); (8%uint63, 19%uint63); (20%uint63, 5%uint63); (25%uint63, 24%uint63); (35%uint63, 30%uint63); (41%uint63, 44%uint63); (9%uint63, 43%uint63); (23%uint63, 10%uint63); (13%uint63, 33%uint63); (18%uint63, 47%uint63); (7%uint63, 17%uint63); (62%uint63, 44%uint63); (15%uint63, 43%uint63); (22%uint63, 33%uint63); (57%uint63, 16%uint63); (31%uint63, 33%uint63); (20%uint63, 21%uint63); (8%uint63, 54%uint63); (52%uint63, 47%uint63); (20%uint63, 27%uint63); (7%uint63, 17%uint63); (49%uint63, 26%uint63); (29%uint63, 43%uint63); (8%uint63, 63%uint63); (45%uint63, 47%uint63); (41%uint63, 44%uint63); (7%uint63, 17%uint63); (52%uint63, 47%uint63); (62%uint63, 44%uint63); (28%uint63, 60%uint63); (36%uint63, 43%uint63); (49%uint63, 37%uint63); (62%uint63, 44%uint63); (39%uint63, 43%uint63); (40%uint63, 43%uint63); (41%uint63, 44%uint63); (41%uint63, 44%uint63); (49%uint63, 38%uint63); (52%uint63, 47%uint63); (42%uint63, 33%uint63); (7%uint63, 17%uint63); (57%uint63, 46%uint63); (32%uint63, 43%uint63); (7%uint63, 17%uint63); (45%uint63, 47%uint63); (20%uint63, 50%uint63); (8%uint63, 63%uint63); (56%uint63, 43%uint63); (57%uint63, 34%uint63); (59%uint63, 43%uint63); (31%uint63, 33%uint63); (62%uint63, 44%uint63); (62%uint63, 44%uint63); (20%uint63, 27%uint63); (62%uint63, 44%uint63); (41%uint63, 44%uint63); (48%uint63, 60%uint63); (58%uint63, 43%uint63); (49%uint63, 53%uint63); (31%uint63, 33%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 11%uint63); (7%uint63, 17%uint63); (10%uint63, 14%uint63); (9%uint63, 19%uint63); (22%uint63, 5%uint63); (23%uint63, 24%uint63); (12%uint63, 42%uint63); (34%uint63, 30%uint63); (26%uint63, 8%uint63); (13%uint63, 32%uint63); (39%uint63, 38%uint63); (20%uint63, 44%uint63); (58%uint63, 17%uint63); (16%uint63, 42%uint63); (60%uint63, 38%uint63); (28%uint63, 32%uint63); (35%uint63, 42%uint63); (37%uint63, 32%uint63); (59%uint63, 15%uint63); (9%uint63, 57%uint63); (22%uint63, 21%uint63); (54%uint63, 18%uint63); (58%uint63, 17%uint63); (9%uint63, 57%uint63); (22%uint63, 25%uint63); (45%uint63, 42%uint63); (52%uint63, 44%uint63); (46%uint63, 42%uint63); (58%uint63, 17%uint63); (49%uint63, 44%uint63); (31%uint63, 53%uint63); (43%uint63, 42%uint63); (54%uint63, 27%uint63); (39%uint63, 38%uint63); (60%uint63, 38%uint63); (52%uint63, 44%uint63); (58%uint63, 17%uint63); (54%uint63, 29%uint63); (36%uint63, 42%uint63); (63%uint63, 42%uint63); (47%uint63, 32%uint63); (60%uint63, 38%uint63); (58%uint63, 17%uint63); (39%uint63, 38%uint63); (39%uint63, 38%uint63); (52%uint63, 44%uint63); (9%uint63, 57%uint63); (59%uint63, 40%uint63); (61%uint63, 42%uint63); (49%uint63, 44%uint63); (59%uint63, 33%uint63); (51%uint63, 53%uint63); (22%uint63, 48%uint63); (61%uint63, 42%uint63); (60%uint63, 38%uint63); (37%uint63, 32%uint63); (23%uint63, 24%uint63); (22%uint63, 25%uint63); (54%uint63, 41%uint63); (60%uint63, 38%uint63); (56%uint63, 42%uint63); (39%uint63, 38%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_00 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LE1RA_1LC0LE_1RF1LA_0RG0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LC_1RE1LA_1RC0RE_1LF1RA_0LG0LF_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_01 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RF0LD_0LE0LC_1RF1RA_0RG---_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LC_1LF0RD_0RE0RC_1LF1LA_0LG---_0LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_1LC0LC_1LG0RF_0RG0RC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_1RC0RC_1RG0LF_0LG0LC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_1LC0LC_1LG0RF_1RG0RC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA0LA_1RC0RC_1RG0LF_1LG0LC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LG0LB_0RF0RE_---0RC_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RG0RB_0LF0LE_---0LC_0RA1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LB_1RB0LA_1LF0RF_1RG0LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RB_1LB0RA_1RF0LF_1LG0RE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD0RC_1LA0LA_---1RF_0RD0LG_1LB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LE_1LD0LC_1RA0RA_---1LF_0LD0RG_1RB1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0RD_1LE0LE_1LA0RA_1LC0RG_0RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LF_---0LD_1RE0RE_1RA0LA_1RC0LG_0LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0RD_1LE0LE_1LA0RA_1LC0RG_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LF_---0LD_1RE0RE_1RA0LA_1RC0LG_1LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1RA_1LG0LE_1RF1LA_0RC0RF_1LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LG_---1LA_1RG0RE_1LF1RA_0LC0LF_1RE1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_1RE0RE_0RF1RD_1RC1LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_1LE0LE_0LF1LD_1LC1RB_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_1RE0RE_0RF1RD_1RC1LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_1LE0LE_0LF1LD_1LC1RB_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_12 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RE_1LE0RF_0LF0RA_0RG0LG_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LE_1RE0LF_0RF0LA_0LG0RG_0RA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_13 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0RE_0LG1LE_1RF0LA_1RB1RD_0LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC---_1RD0LE_0RG1RE_1LF0RA_1LB1LD_0RE0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_14 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0RF_0LA1LE_0LD1LC_1LE0RG_1LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC---_1RD0LF_0RA1RE_0RD1RC_1RE0LG_1RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_15 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1LE_1RE0LC_1LC0RF_0RA0RG_1RE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC---_1RD1RE_1LE0RC_1RC0LF_0LA0LG_1LE0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_16 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1LE_0LA0LE_1LA0RF_1RG0RB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1RE_0RA0RE_1RA0LF_1LG0LB_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_17 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_0LA0LE_0RF0RG_1RB1LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_0RA0RE_0LF0LG_1LB1RB_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_18 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_1RF0LE_0RF0RG_1RB1LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_1LF0RE_0LF0LG_1LB1RB_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_19 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RD_0LE1RF_1LC0LC_1RB1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0LD_0RE1LF_1RC0RC_1LB1LG_0RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_20 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RE_0LA0LE_0RF0RG_1RB1LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1LE_0RA0RE_0LF0LG_1LB1RB_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_21 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RF_1RE0LF_1RB1LB_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1LF_1LE0RF_1LB1RB_0LE0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_22 : ~halts (TM_from_str "1RB1LD_1RC0LB_0RD---_1LE0RG_1LF1RA_0LE0LB_0RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RB_0LD---_1RE0LG_1RF1LA_0RE0RB_0LE0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_23 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LD0LE_1LA1LE_1RF1LA_0RF0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RC_1RD0RE_1RA1RE_1LF1RA_0LF0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_24 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LD0LE_1RD1LE_1RF1LA_0RF0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RC_1RD0RE_1LD1RE_1LF1RA_0LF0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_25 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LD0LE_1RG1LE_1RF1LA_0RF0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RC_1RD0RE_1LG1RE_1LF1RA_0LF0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_26 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA1LA_1RE1LB_0RF0RA_---0RG_1LD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA1RA_1LE1RB_0LF0LA_---0LG_1RD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_27 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA1LA_1RE1LB_0RF0RA_---0RG_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA1RA_1LE1RB_0LF0LA_---0LG_1LC1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_28 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RF_1RB0LE_0LF1LE_1RG0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA0LF_1LB0RE_0RF1RE_1LG0LA_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_29 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0RG_0LA1LE_0RB0RF_1LF1RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0LG_0RA1RE_0LB0LF_1RF1LE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_30 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0RG_0LA1LE_0RB0RF_1RE1RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0LG_0RA1RE_0LB0LF_1LE1LE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_31 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE0RF_1RD0LB_0RA0RE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE0LF_1LD0RB_0LA0LE_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_32 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1LG_1LE0RF_0LB1LD_---0RA_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1RG_1RE0LF_0RB1RD_---0LA_0RA0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_33 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1RF_0LE0LB_1LC0RG_0RC0RE_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1LF_0RE0RB_1RC0LG_0LC0LE_0RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_34 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_1RG0LE_1LF1LA_1RD0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_1LG0RE_1RF1RA_1LD0RB_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_35 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0LE1RE_1LB0LF_0RF0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0RE1LE_1RB0RF_0LF0LD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_36 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0LE1RE_1LB0LF_0RF1LB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0RE1LE_1RB0RF_0LF1RB_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_37 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0RD0RE_1RC0LF_1LE1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0LD0LE_1LC0RF_1RE1RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_38 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LG_1RG0LE_1RF1LE_0RD1LA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RG_1LG0RE_1LF1RE_0LD1RA_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_39 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RC_1LE0RF_1LA1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD1LC_1RE0LF_1RA1RF_1LG0RE_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_40 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LC_1LG1RE_---0RF_1RD0RD_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RC_1RG1LE_---0LF_1LD0LD_0RA1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_41 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_0RF1RF_0LG1RD_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LE_1RC0RA_0LF1LF_0RG1LD_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_42 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RF_1LF0LE_1RE1LF_1LA0RG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD0LF_1RF0RE_1LE1RF_1RA0LG_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_43 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD---_1RE0LG_1RF1LF_1LF1LA_0LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD---_1LE0RG_1LF1RF_1RF1RA_0RD0RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_44 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0LE_1LF1LA_0LD---_0RG0RG_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0RE_1RF1RA_0RD---_0LG0LG_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_45 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0LE_1LF1LA_0LD---_1RF0RG_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0RE_1RF1RA_0RD---_1LF0LG_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_46 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0LE_1LF1LA_0LD---_1RG0RG_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0RE_1RF1RA_0RD---_1LG0LG_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_47 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RF_1LB0LE_0RC0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LF_1RB0RE_0LC0RD_0LG0LA_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_48 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RF_1LB0LE_1RG0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LF_1RB0RE_1LG0RD_0LG0LA_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_49 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0LA_1RE1LC_---0RF_0LF1RG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0RA_1LE1RC_---0LF_0RF1LG_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_50 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0LA_1RE1LC_---0RF_0LG1RG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0RA_1LE1RC_---0LF_0RG1LG_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_51 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0LE_1RB0LC_1LC0RF_0RG---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0RE_1LB0RC_1RC0LF_0LG---_0LA0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_52 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC1LC_0RF1RD_0RA1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC1RC_0LF1LD_0LA1LG_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_53 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_1LF0LC_0RB0LC_1RG0LB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LD_1RF0RC_0LB0RC_1LG0RB_---0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_54 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RF_1LC0LD_0RG1RD_---1RB_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LF_1RC0RD_0LG1LD_---1LB_1LD0LF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_55 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_1LC0LD_0RF0LE_1RD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_1RC0RD_0LF0RE_1LD0LG_---1LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_055_56 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_1LC0LD_0RF0LE_1RD1RE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_1RC0RD_0LF0RE_1LD1LE_---1LB") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_57 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0LA_1LA1LB_0RG1RF_1LA1RB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0RA_1RA1RB_0LG1LF_1RA1LB_---1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_58 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0LA_1LA1LB_1RG1RF_1LA1RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0RA_1RA1RB_1LG1LF_1RA1LB_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_59 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RE_0LE0LA_1LA1RE_0RG1LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LE_0RE0RA_1RA1LE_0LG1RD_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_60 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RD_1LE0LA_1LA0LD_---0RG_0RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LD_1RE0RA_1RA0RD_---0LG_0LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_61 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RD_1LE0LA_1LA0LD_---0RG_0RF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LD_1RE0RA_1RA0RD_---0LG_0LF1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_62 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RD_1LE0LA_1LA0LD_---0RG_1LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LD_1RE0RA_1RA0RD_---0LG_1RA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_63 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RD_1LE0LA_1LA0LD_---0RG_1RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LD_1RE0RA_1RA0RD_---0LG_1LE0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_64 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LG0RE_---1RB_0RD0RA_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_1RG0LE_---1LB_0LD0LA_1RC1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_65 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LG1RE_---0LF_0RD0RA_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_1RG1LE_---0RF_0LD0LA_1RC1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_66 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1LC1LE_0LA0LB_0RG0LA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1RC1RE_0RA0RB_0LG0RA_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_67 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1LE0LD_0LA0RG_1RE---_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1RE0RD_0RA0LG_1LE---_0RA1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_68 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_0LE0LA_1LA1RE_0RG1LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LE_0RE0RA_1RA1LE_0LG1RD_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_69 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LC1LE_1LB0LA_0RG0RB_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RC1RE_1RB0RA_0LG0LB_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_70 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LC1LE_1LB0LA_0RG1LF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RC1RE_1RB0RA_0LG1RF_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_71 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LC1LE_1LB0LA_0RG1RB_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RC1RE_1RB0RA_0LG1LB_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_72 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LC1LE_1LB0LA_1RG0RB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RC1RE_1RB0RA_1LG0LB_---1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_73 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LC1LE_1LB0LA_1RG1RB_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RC1RE_1RB0RA_1LG1LB_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_74 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LA_1LG1LE_1LA0RB_---1RE_0RC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0RA_1RG1RE_1RA0LB_---1LE_0LC1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_75 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RE_1LA0LC_1RD1LG_---1RG_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LE_1RA0RC_1LD1RG_---1LG_1LF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_76 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LA_0LE1LB_1LA1RE_0RG0RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0RA_0RE1RB_1RA1LE_0LG0LE_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_77 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LA_0LE1LB_1LA1RE_1RG0RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0RA_0RE1RB_1RA1LE_1LG0LE_---1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_78 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LG_1LA0LE_1LD0RC_---1RG_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1RG_1RA0RE_1RD0LC_---1LG_1LF0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_79 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_1LC0LE_0LB0LC_1RC1RB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LF_1RC0RE_0RB0RC_1LC1LB_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_80 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LD_1LC0RE_0RD1RF_---0LC_1LF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RD_1RC0LE_0LD1LF_---0RC_1RF1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_81 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LC0LA_0RE1LB_---1LF_1LA1RB_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RC0RA_0LE1RB_---1RF_1RA1LB_0LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_82 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0LA_1RB0RE_1RD1LF_0LE0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0RA_1LB0LE_1LD1RF_0RE0RD_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_83 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0LC_1RE1LE_1LC0RF_1LC0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0RC_1LE1RE_1RC0LF_1RC0LA_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_84 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RB_0LA1RE_1RF1LE_---1LG_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LB_0RA1LE_1LF1RE_---1RG_0LD0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_85 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_1LE0LF_0LA0LD_0LA0RB_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LF_1RE0RF_0RA0RD_0RA0LB_0RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_86 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD1RG_0LB0RE_1LF1RE_1LB0LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RA_1LD1LG_0RB0LE_1RF1LE_1RB0RA_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_87 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RD_0LF0RE_1RG0RA_0LC0RB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LD_0RF0LE_1LG0LA_0RC0LB_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_88 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0LA_1RE0RG_0LB0RF_0LB1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0RA_1LE0LG_0RB0LF_0RB1LA_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_89 : ~halts (TM_from_str "1RB1LD_1RC1LC_1RD0RF_1LE0LD_1LB1LA_---0RG_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RC_1LD0LF_1RE0RD_1RB1RA_---0LG_0LA1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_90 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0RG0LE_1LB1LF_1RF0LB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RE_0RA0LC_0LG0RE_1RB1RF_1LF0RB_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_91 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RG_1LC1RE_1LC0LB_0RA0RD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA0LG_1RC1LE_1RC0RB_0LA0LD_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_92 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD1RE_1LE1RF_1LA1RG_---0LA_1RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD1LE_1RE1LF_1RA1LG_---0RA_1LB0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_93 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0LE_0LC0RG_0LF1LC_1LB0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1RF_1LD0RE_0RC0LG_0RF1RC_1RB0LF_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_055_94 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LE_1RE1LC_0RF0LD_0RG1LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RE_1LE1RC_0LF0RD_0LG1RC_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_95 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1LE0LE_0LF0RA_1LA0LA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1RE0RE_0RF0LA_1RA0RA_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_96 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD1RG_1LE0LE_0LF0RA_1LA0LA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD1LG_1RE0RE_0RF0LA_1RA0RA_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_97 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0LF_1LA1LE_1RF0RB_0RG0RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0RF_1RA1RE_1LF0LB_0LG0LC_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_055_98 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RB_1LC0LD_1LG1RF_1RG---_1RC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LB_1RC0RD_1RG1LF_1LG---_1LC0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_055_99 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RF_1LC1LA_---0LD_1RA1RG_1RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LF_1RC1RA_---0RD_1LA1LG_1LC1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
