(* FAR7_007.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 7/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 4%uint63); (2%uint63, 6%uint63); (3%uint63, 7%uint63); (5%uint63, 10%uint63); (9%uint63, 25%uint63); (8%uint63, 19%uint63); (11%uint63, 26%uint63); (17%uint63, 41%uint63); (14%uint63, 23%uint63); (12%uint63, 31%uint63); (20%uint63, 42%uint63); (15%uint63, 32%uint63); (13%uint63, 46%uint63); (22%uint63, 29%uint63); (18%uint63, 43%uint63); (16%uint63, 47%uint63); (40%uint63, 33%uint63); (21%uint63, 63%uint63); (28%uint63, 54%uint63); (37%uint63, 42%uint63); (27%uint63, 63%uint63); (24%uint63, 47%uint63); (30%uint63, 19%uint63); (51%uint63, 42%uint63); (53%uint63, 59%uint63); (9%uint63, 25%uint63); (9%uint63, 25%uint63); (39%uint63, 47%uint63); (45%uint63, 54%uint63); (20%uint63, 42%uint63); (49%uint63, 23%uint63); (36%uint63, 26%uint63); (38%uint63, 26%uint63); (20%uint63, 42%uint63); (50%uint63, 47%uint63); (52%uint63, 47%uint63); (34%uint63, 32%uint63); (48%uint63, 63%uint63); (35%uint63, 32%uint63); (53%uint63, 59%uint63); (44%uint63, 19%uint63); (9%uint63, 25%uint63); (9%uint63, 25%uint63); (51%uint63, 42%uint63); (58%uint63, 23%uint63); (61%uint63, 54%uint63); (17%uint63, 41%uint63); (17%uint63, 41%uint63); (62%uint63, 47%uint63); (18%uint63, 43%uint63); (40%uint63, 33%uint63); (57%uint63, 63%uint63); (40%uint63, 33%uint63); (60%uint63, 19%uint63); (51%uint63, 42%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (62%uint63, 47%uint63); (18%uint63, 43%uint63); (20%uint63, 42%uint63); (58%uint63, 23%uint63); (61%uint63, 54%uint63); (53%uint63, 59%uint63); (38%uint63, 26%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 4%uint63); (3%uint63, 23%uint63); (7%uint63, 6%uint63); (8%uint63, 26%uint63); (57%uint63, 54%uint63); (10%uint63, 27%uint63); (58%uint63, 55%uint63); (9%uint63, 25%uint63); (59%uint63, 56%uint63); (11%uint63, 28%uint63); (61%uint63, 60%uint63); (13%uint63, 34%uint63); (63%uint63, 62%uint63); (15%uint63, 36%uint63); (63%uint63, 62%uint63); (63%uint63, 62%uint63); (16%uint63, 43%uint63); (63%uint63, 62%uint63); (63%uint63, 62%uint63); (18%uint63, 49%uint63); (19%uint63, 50%uint63); (19%uint63, 50%uint63); (24%uint63, 23%uint63); (7%uint63, 29%uint63); (10%uint63, 31%uint63); (30%uint63, 23%uint63); (32%uint63, 23%uint63); (10%uint63, 33%uint63); (12%uint63, 27%uint63); (7%uint63, 40%uint63); (35%uint63, 23%uint63); (7%uint63, 41%uint63); (39%uint63, 23%uint63); (10%uint63, 37%uint63); (7%uint63, 46%uint63); (10%uint63, 38%uint63); (44%uint63, 23%uint63); (45%uint63, 23%uint63); (7%uint63, 48%uint63); (14%uint63, 27%uint63); (17%uint63, 27%uint63); (47%uint63, 23%uint63); (10%uint63, 42%uint63); (7%uint63, 51%uint63); (7%uint63, 52%uint63); (20%uint63, 27%uint63); (7%uint63, 52%uint63); (21%uint63, 27%uint63); (10%uint63, 53%uint63); (10%uint63, 53%uint63); (22%uint63, 27%uint63); (22%uint63, 27%uint63); (47%uint63, 23%uint63); (8%uint63, 26%uint63); (8%uint63, 26%uint63); (8%uint63, 26%uint63); (57%uint63, 54%uint63); (57%uint63, 54%uint63); (57%uint63, 54%uint63); (8%uint63, 26%uint63); (57%uint63, 54%uint63); (8%uint63, 26%uint63); (57%uint63, 54%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (51%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (29%uint63, 23%uint63); (30%uint63, 24%uint63); (31%uint63, 32%uint63); (36%uint63, 33%uint63); (47%uint63, 45%uint63); (49%uint63, 46%uint63); (49%uint63, 46%uint63); (52%uint63, 57%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (6%uint63, 25%uint63); (6%uint63, 28%uint63); (7%uint63, 9%uint63); (7%uint63, 10%uint63); (51%uint63, 26%uint63); (51%uint63, 27%uint63); (7%uint63, 11%uint63); (53%uint63, 57%uint63); (54%uint63, 57%uint63); (7%uint63, 12%uint63); (5%uint63, 37%uint63); (5%uint63, 38%uint63); (5%uint63, 39%uint63); (51%uint63, 34%uint63); (51%uint63, 35%uint63); (55%uint63, 57%uint63); (56%uint63, 57%uint63); (5%uint63, 40%uint63); (6%uint63, 41%uint63); (6%uint63, 42%uint63); (6%uint63, 43%uint63); (6%uint63, 44%uint63); (7%uint63, 13%uint63); (7%uint63, 14%uint63); (7%uint63, 15%uint63); (7%uint63, 15%uint63); (51%uint63, 50%uint63); (51%uint63, 50%uint63); (5%uint63, 48%uint63); (6%uint63, 44%uint63); (5%uint63, 48%uint63); (56%uint63, 57%uint63); (5%uint63, 59%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (61%uint63, 58%uint63); (63%uint63, 60%uint63); (6%uint63, 28%uint63); (63%uint63, 60%uint63); (5%uint63, 62%uint63); (6%uint63, 28%uint63); (5%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 6%uint63); (3%uint63, 27%uint63); (22%uint63, 8%uint63); (23%uint63, 10%uint63); (24%uint63, 13%uint63); (4%uint63, 30%uint63); (25%uint63, 16%uint63); (5%uint63, 32%uint63); (26%uint63, 17%uint63); (7%uint63, 33%uint63); (28%uint63, 18%uint63); (29%uint63, 19%uint63); (9%uint63, 34%uint63); (31%uint63, 20%uint63); (31%uint63, 20%uint63); (11%uint63, 35%uint63); (12%uint63, 36%uint63); (14%uint63, 38%uint63); (15%uint63, 40%uint63); (15%uint63, 40%uint63); (21%uint63, 39%uint63); (21%uint63, 41%uint63); (21%uint63, 43%uint63); (21%uint63, 49%uint63); (21%uint63, 56%uint63); (21%uint63, 58%uint63); (37%uint63, 27%uint63); (21%uint63, 58%uint63); (21%uint63, 58%uint63); (42%uint63, 27%uint63); (21%uint63, 58%uint63); (57%uint63, 27%uint63); (62%uint63, 27%uint63); (63%uint63, 27%uint63); (63%uint63, 27%uint63); (63%uint63, 27%uint63); (22%uint63, 45%uint63); (63%uint63, 27%uint63); (47%uint63, 53%uint63); (63%uint63, 27%uint63); (50%uint63, 55%uint63); (22%uint63, 59%uint63); (51%uint63, 55%uint63); (48%uint63, 34%uint63); (46%uint63, 32%uint63); (24%uint63, 44%uint63); (23%uint63, 10%uint63); (26%uint63, 52%uint63); (51%uint63, 55%uint63); (23%uint63, 10%uint63); (23%uint63, 10%uint63); (12%uint63, 36%uint63); (42%uint63, 27%uint63); (60%uint63, 34%uint63); (42%uint63, 27%uint63); (51%uint63, 55%uint63); (22%uint63, 59%uint63); (51%uint63, 55%uint63); (46%uint63, 32%uint63); (26%uint63, 52%uint63); (60%uint63, 34%uint63); (22%uint63, 59%uint63); (22%uint63, 59%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (23%uint63, 3%uint63); (16%uint63, 7%uint63); (8%uint63, 13%uint63); (32%uint63, 6%uint63); (22%uint63, 11%uint63); (10%uint63, 38%uint63); (41%uint63, 9%uint63); (30%uint63, 28%uint63); (54%uint63, 12%uint63); (14%uint63, 53%uint63); (50%uint63, 28%uint63); (35%uint63, 25%uint63); (54%uint63, 19%uint63); (16%uint63, 17%uint63); (32%uint63, 18%uint63); (29%uint63, 38%uint63); (22%uint63, 20%uint63); (50%uint63, 28%uint63); (26%uint63, 53%uint63); (16%uint63, 24%uint63); (32%uint63, 31%uint63); (23%uint63, 15%uint63); (40%uint63, 38%uint63); (42%uint63, 25%uint63); (54%uint63, 36%uint63); (16%uint63, 33%uint63); (46%uint63, 53%uint63); (54%uint63, 43%uint63); (32%uint63, 48%uint63); (22%uint63, 34%uint63); (23%uint63, 21%uint63); (57%uint63, 38%uint63); (44%uint63, 53%uint63); (41%uint63, 39%uint63); (50%uint63, 28%uint63); (16%uint63, 47%uint63); (35%uint63, 58%uint63); (30%uint63, 49%uint63); (54%uint63, 55%uint63); (23%uint63, 27%uint63); (41%uint63, 51%uint63); (50%uint63, 28%uint63); (54%uint63, 36%uint63); (16%uint63, 56%uint63); (54%uint63, 52%uint63); (57%uint63, 38%uint63); (22%uint63, 34%uint63); (59%uint63, 53%uint63); (32%uint63, 48%uint63); (30%uint63, 49%uint63); (50%uint63, 28%uint63); (35%uint63, 58%uint63); (23%uint63, 37%uint63); (50%uint63, 28%uint63); (57%uint63, 38%uint63); (54%uint63, 55%uint63); (42%uint63, 25%uint63); (54%uint63, 52%uint63); (26%uint63, 53%uint63); (26%uint63, 53%uint63); (26%uint63, 53%uint63); (26%uint63, 53%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (14%uint63, 7%uint63); (24%uint63, 2%uint63); (8%uint63, 13%uint63); (34%uint63, 6%uint63); (20%uint63, 11%uint63); (10%uint63, 40%uint63); (44%uint63, 9%uint63); (25%uint63, 33%uint63); (56%uint63, 12%uint63); (16%uint63, 57%uint63); (39%uint63, 33%uint63); (36%uint63, 27%uint63); (34%uint63, 15%uint63); (20%uint63, 21%uint63); (56%uint63, 18%uint63); (14%uint63, 19%uint63); (53%uint63, 33%uint63); (28%uint63, 40%uint63); (34%uint63, 23%uint63); (31%uint63, 57%uint63); (14%uint63, 26%uint63); (20%uint63, 45%uint63); (24%uint63, 17%uint63); (34%uint63, 38%uint63); (41%uint63, 40%uint63); (43%uint63, 27%uint63); (56%uint63, 47%uint63); (14%uint63, 35%uint63); (25%uint63, 54%uint63); (56%uint63, 32%uint63); (53%uint63, 33%uint63); (46%uint63, 57%uint63); (24%uint63, 22%uint63); (58%uint63, 40%uint63); (44%uint63, 30%uint63); (25%uint63, 54%uint63); (20%uint63, 45%uint63); (34%uint63, 38%uint63); (36%uint63, 55%uint63); (56%uint63, 47%uint63); (14%uint63, 49%uint63); (44%uint63, 37%uint63); (24%uint63, 29%uint63); (51%uint63, 57%uint63); (56%uint63, 50%uint63); (39%uint63, 33%uint63); (14%uint63, 49%uint63); (58%uint63, 40%uint63); (53%uint63, 33%uint63); (56%uint63, 52%uint63); (53%uint63, 33%uint63); (34%uint63, 38%uint63); (46%uint63, 57%uint63); (43%uint63, 27%uint63); (24%uint63, 42%uint63); (36%uint63, 55%uint63); (56%uint63, 47%uint63); (25%uint63, 54%uint63); (31%uint63, 57%uint63); (31%uint63, 57%uint63); (31%uint63, 57%uint63); (31%uint63, 57%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 7%uint63); (3%uint63, 11%uint63); (3%uint63, 14%uint63); (3%uint63, 16%uint63); (10%uint63, 38%uint63); (42%uint63, 18%uint63); (12%uint63, 39%uint63); (17%uint63, 40%uint63); (3%uint63, 20%uint63); (4%uint63, 6%uint63); (3%uint63, 24%uint63); (21%uint63, 41%uint63); (4%uint63, 8%uint63); (22%uint63, 43%uint63); (4%uint63, 9%uint63); (3%uint63, 27%uint63); (46%uint63, 44%uint63); (26%uint63, 45%uint63); (4%uint63, 13%uint63); (3%uint63, 29%uint63); (3%uint63, 33%uint63); (28%uint63, 54%uint63); (4%uint63, 15%uint63); (28%uint63, 54%uint63); (3%uint63, 35%uint63); (4%uint63, 19%uint63); (3%uint63, 35%uint63); (4%uint63, 23%uint63); (47%uint63, 51%uint63); (48%uint63, 52%uint63); (49%uint63, 53%uint63); (4%uint63, 25%uint63); (50%uint63, 56%uint63); (4%uint63, 25%uint63); (55%uint63, 57%uint63); (55%uint63, 57%uint63); (42%uint63, 30%uint63); (42%uint63, 31%uint63); (42%uint63, 32%uint63); (42%uint63, 34%uint63); (3%uint63, 16%uint63); (42%uint63, 36%uint63); (46%uint63, 44%uint63); (42%uint63, 37%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (46%uint63, 44%uint63); (46%uint63, 44%uint63); (46%uint63, 44%uint63); (42%uint63, 37%uint63); (3%uint63, 16%uint63); (46%uint63, 44%uint63); (46%uint63, 44%uint63); (26%uint63, 45%uint63); (17%uint63, 40%uint63); (12%uint63, 39%uint63); (12%uint63, 39%uint63); (12%uint63, 39%uint63); (12%uint63, 39%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_007_00 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LG1LD_1RE1LE_1LA0RF_0RB0RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RG1RD_1LE1RE_1RA0LF_0LB0LC_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_01 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RF_1LE1RG_0LD0LA_0RD0RC_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LF_1RE1LG_0RD0RA_0LD0LC_1LA1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_02 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LD_1LE0RF_1RA0LA_0RG0LE_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0RD_1RE0LF_1LA0RA_0LG0RE_1RD0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_03 : ~halts (TM_from_str "1RB0LA_0RC0LA_0RD---_1LD1LE_1RF1RA_1LG0RE_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RA_0LD---_1RD1RE_1LF1LA_1RG0LE_1LE0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_04 : ~halts (TM_from_str "1RB0LA_0RC0LA_1RD0LD_0LE0RE_0RG1RF_1LA---_1LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RA_1LD0RD_0RE0LE_0LG1LF_1RA---_1RF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_05 : ~halts (TM_from_str "1RB0LA_0RC0LC_1RD0RF_1RE0LE_1LD0RA_1LG---_0LG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RC_1LD0LF_1LE0RE_1RD0LA_1RG---_0RG0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_06 : ~halts (TM_from_str "1RB0LA_0RC0LC_1RD0RG_1LE1RE_1RA1LF_0LE0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RC_1LD0LG_1RE1LE_1LA1RF_0RE0LD_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_07 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD---_1LD1LE_1RF1RA_1LG0RE_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD---_1RD1RE_1LF1LA_1RG0LE_1LE0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_08 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RE_---1LA_0RF0RB_1LF1RG_0LE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LE_---1RA_0LF0LB_1RF1LG_0RE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_09 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RE_0LA1LA_0RF0RG_1LF0RB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LE_0RA1RA_0LF0LG_1RF0LB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_10 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RE_0LA1LA_0RF1RG_1LF0RB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LE_0RA1RA_0LF1LG_1RF0LB_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_11 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RE_0LG1LA_0RF0RB_1LF0RB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LE_0RG1RA_0LF0LB_1RF0LB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_12 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RE_1LG1LA_0RF0RB_1LF0RB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LE_1RG1RA_0LF0LB_1RF0LB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_13 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RG_0LD0RE_1LF0RB_0LA---_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_0RD1LG_0RD0LE_1RF0LB_0RA---_0LE0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_14 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RF_1RB---_0LD1LA_0RG0RB_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LF_1LB---_0RD1RA_0LG0LB_1RG0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_15 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LD_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_16 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LF_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_17 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RE_1LE0RA_1RG1LF_0LD0RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LE_1RE0LA_1LG1RF_0RD0LD_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_18 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RE_1LE0RA_1RG1LF_0LD0RF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LE_1RE0LA_1LG1RF_0RD0LF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_19 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RG_1LE0RA_0RA1LF_0LD0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LG_1RE0LA_0LA1RF_0RD0LD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_20 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RG_1LE0RA_0RA1LF_0LD0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LG_1RE0LA_0LA1RF_0RD0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_21 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RG_1LE0RA_0RA1LF_0LD0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LG_1RE0LA_0LA1RF_0RD0LF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_22 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD1RG_1LE0RA_0RA1LF_0LD0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD1LG_1RE0LA_0LA1RF_0RD0LD_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_23 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD---_1LE1RE_1RA1LF_0LE0RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD---_1RE1LE_1LA1RF_0RE0LG_1LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_24 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD---_1LE1RE_1RA1LF_0LE0RD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD---_1RE1LE_1LA1RF_0RE0LD_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_25 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD---_1LE1RE_1RA1LF_0LE0RD_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD---_1RE1LE_1LA1RF_0RE0LD_1LA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_26 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LD_0LE0RF_1LE1LA_0RG0RB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0LA_0LD0RD_0RE0LF_1RE1RA_0LG0LB_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_27 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD0RF_1LE1RG_1RG0LA_1LA---_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0LB_0RD0LF_1RE1LG_1LG0RA_1RA---_1LD1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_28 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RE_1LE1LC_1RG1LF_1LA1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0LB_0RD1LE_1RE1RC_1LG1RF_1RA1RD_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_29 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0LF_0LE0LD_1LB0LC_1RG1RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0RF_0RE0RD_1RB0RC_1LG1LE_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_30 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RC_1LE1LG_1RA0LE_---1RE_0RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LC_1RE1RG_1LA0RE_---1LE_0LG0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_31 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD0LC_1RE0RG_1RF0RA_1LB1LF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD0RC_1LE0LG_1LF0LA_1RB1RF_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_32 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD0RG_1LE1RE_1RA1LF_0LE0RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD0LG_1RE1LE_1LA1RF_0RE0LD_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_33 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD---_1LD1LE_1RF1RA_1LG0RE_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD---_1RD1RE_1LF1LA_1RG0LE_1LE0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_34 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD0LE_1RE0RG_1LC1LF_0LC0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD0RE_1LE0LG_1RC1RF_0RC0LF_0LA---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_35 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1RB0LE_1LG0RF_0RB---_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1LB0RE_1RG0LF_0LB---_0RD1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_36 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1LG_1RE0RF_1LA0RB_0LE0LF_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD1RG_1LE0LF_1RA0LB_0RE0RF_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_37 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LC0RF_1RC1LA_0RG---_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RC0LF_1LC1RA_0LG---_1RA0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_38 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0RD_1RF1RC_0RC1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0LD_1LF1LC_0LC1LG_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_39 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD0LD_0LE0RE_0RG1RF_1LA---_0LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD0RD_0RE0LE_0LG1LF_1RA---_0RF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_40 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0LC_1LE0RG_0RF1LC_---0RA_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD0RC_1RE0LG_0LF1RC_---0LA_0LD1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_41 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RD_1LE0RG_1RF1LF_1LA0RF_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LD_1RE0LG_1LF1RF_1RA0LF_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_42 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD0RG_1LD1LE_1RA0LE_---1RG_0RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD0LG_1RD1RE_1LA0RE_---1LG_0LB1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_43 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD0LD_0LE0RE_0RG1RF_1LA---_0LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD0RD_0RE0LE_0LG1LF_1RA---_0RF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_44 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD0RF_1LE0LA_0LA0LC_0RG---_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD0LF_1RE0RA_0RA0RC_0LG---_1LA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_45 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RC_1LE0RB_1LF0LF_1RA0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LC_1RE0LB_1RF0RF_1LA0RD_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_46 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1LE_0LE0RD_0RA0LF_1LC1LF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1RE_0RE0LD_0LA0RF_1RC1RF_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_47 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0RE_1LE0RB_1RC0LF_1LE1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD0LE_1RE0LB_1LC0RF_1RE1RA_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_48 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0RE_1LE0RB_1RC0LF_1LE1LA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD0LE_1RE0LB_1LC0RF_1RE1RA_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_49 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD1LB_0RG0RE_1RA0RD_0LA1LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD1RB_0LG0LE_1LA0LD_0RA1RF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_50 : ~halts (TM_from_str "1RB0LA_1LC0RA_1LD0LB_0RE1LG_0RF1RE_---0RG_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LA_1RD0RB_0LE1RG_0LF1LE_---0LG_1LA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_51 : ~halts (TM_from_str "1RB0LA_1LC0RC_---0RD_0LF1LE_1LD1LF_1RA0RG_0RF1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LC_---0LD_0RF1RE_1RD1RF_1LA0LG_0LF1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_52 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE0LD_1LA1LF_---1RD_1RG0RF_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE0RD_1RA1RF_---1LD_1LG0LF_1LB1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_53 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE0LD_1LA1LF_0LG1RD_1RE0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE0RD_1RA1RF_0RG1LD_1LE0LF_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_54 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RF0LD_1LE0RC_1RE1RA_0LA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LF0RD_1RE0LC_1LE1LA_0RA1LG_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_55 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RF0LD_1LE0RC_1RE1RA_1LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LF0RD_1RE0LC_1LE1LA_1RE1LG_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_56 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1RC_---1RE_1RA1RF_0LG0RE_1LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1LC_---1LE_1LA1LF_0RG0LE_1RA1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_57 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1LA1LF_1RF1RG_0LB0RA_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RA0RD_1RA1RF_1LF1LG_0RB0LA_0RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_58 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LB_1LA0LD_0RF1RG_1RB0RC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RB_1RA0RD_0LF1LG_1LB0LC_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_59 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF1LD_1RE1LG_---0RC_1RA1LF_0RG1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF1RD_1LE1RG_---0LC_1LA1RF_0LG1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_60 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF1LD_1RE1LG_---0RC_1RA1LF_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF1RD_1LE1RG_---0LC_1LA1RF_1RC1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_61 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_1LB1LG_0RF1RE_---1RA_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_1RB1RG_0LF1LE_---1LA_1RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_62 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LB_1RB0RA_1RD1RF_1RG1RA_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RB_1LB0LA_1LD1LF_1LG1LA_---1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_63 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LD0LB_1RD0LE_0LD1RA_1RB1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RD0RB_1LD0RE_0RD1LA_1LB1LG_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_64 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RD0LD_1LB1LE_1LA1LD_0RG1RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LD0RD_1RB1RE_1RA1RD_0LG1LF_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_65 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA1LD_0LE0RE_1RA1RC_---0RG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA1RD_0RE0LE_1LA1LC_---0LG_1LE0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_66 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA1LD_0LE1LB_0RB1RG_---1RE_1RC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA1RD_0RE1RB_0LB1LG_---1LE_1LC1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_67 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LB_1RE1LA_0LD0LE_1RF1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RB_1LE1RA_0RD0RE_1LF1LG_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_68 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0LB0LE_1LA1RC_1RG---_0RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0LD_0RB0RE_1RA1LC_1LG---_0LB0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_69 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0LB0LE_1LA1RC_1RG---_0RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0LD_0RB0RE_1RA1LC_1LG---_0LB0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_70 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0LB0LE_1LA1RC_1RG---_0RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0LD_0RB0RE_1RA1LC_1LG---_0LB1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_71 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0LB0LE_1LA1RC_1RG---_0RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0LD_0RB0RE_1RA1LC_1LG---_0LB1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_72 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC0LG_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_73 : ~halts (TM_from_str "1RB0LA_1LC1LA_1RA0LD_1RE1LG_1RF---_0RC0RE_0RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RA_1LA0RD_1LE1RG_1LF---_0LC0LE_0LG0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_74 : ~halts (TM_from_str "1RB0LA_1LC1LC_1RA0LD_1RE1LG_1RF---_0RC0RE_1RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RC_1LA0RD_1LE1RG_1LF---_0LC0LE_1LB0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_75 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0LD_1RE1LG_1RF---_0RC0RE_0RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RD_1LA0RD_1LE1RG_1LF---_0LC0LE_0LG0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_76 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_0LE1RF_0RD1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_0RE1LF_0LD1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_77 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_0RD1RF_0LG1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_0LD1LF_0RG1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_78 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_0RD1RF_0RD1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_0LD1LF_0LD1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_79 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_1LB1RF_0RD1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_1RB1LF_0LD1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_80 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_1LG1RF_0RD1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_1RG1LF_0LD1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_81 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA0RG_1RF1RF_0RD1RD_0LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA0LG_1LF1LF_0LD1LD_0RB1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_007_82 : ~halts (TM_from_str "1RB0LA_1LC1LE_1RD0LB_0RA1RC_0RC0RF_1RC1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RE_1LD0RB_0LA1LC_0LC0LF_1LC1LG_1LE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_83 : ~halts (TM_from_str "1RB0LA_1LC1LF_0RD0LD_0RB0LE_1LA0RG_1RD1RE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1RF_0LD0RD_0LB0RE_1RA0LG_1LD1LE_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_84 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LF0RD_---1RE_0RB1RG_1RA0LB_1RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LA_0RF0LD_---1LE_0LB1LG_1LA0RB_1LC1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_007_85 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LF0RD_---1RE_0RB1RG_1RF0LB_1RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LA_0RF0LD_---1LE_0LB1LG_1LF0RB_1LC1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_86 : ~halts (TM_from_str "1RB0LA_1LC1RA_0RF0RD_1RC1LE_0LD0LC_0LE1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LA_0LF0LD_1LC1RE_0RD0RC_0RE1LG_0RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_87 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_0LF1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_0RF1LG_0LD1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_88 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_0RD1RG_0LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_0LD1LG_0RE1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_89 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_0RD1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_0LD1LG_0LD1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_90 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_1LE1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_1RE1LG_0LD1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_91 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_1RG0LE_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_1LG0RE_0LD1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_92 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1LA0RE_0LB1RF_1RG1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1RA0LE_0RB1LF_1LG1LG_0LD1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_93 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA0LB_1LD0RE_1RF0RG_---0RA_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA0RB_1RD0LE_1LF0LG_---0LA_0RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_94 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA0LB_1LD0RE_1RF0RG_---0RA_1LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA0RB_1RD0LE_1LF0LG_---0LA_1RG1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_007_95 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA0LB_1LD0RE_1RF0RG_---0RA_1RG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA0RB_1RD0LE_1LF0LG_---0LA_1LG1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_96 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LD0LC_1LA1RE_0RA0LF_1RG0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RD0RC_1RA1LE_0LA0RF_1LG0LF_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_97 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_0RA1LG_0RF1RE_1RG1RA_1LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_---0RD_0LA1RG_0LF1LE_1LG1LA_1RA0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_98 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1LA0RF_1RD0RF_1RG0LB_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_---0RD_1RA0LF_1LD0LF_1LG0RB_0LA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_007_99 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1LA0RF_1RD1LF_1RG0LB_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_---0RD_1RA0LF_1LD1RF_1LG0RB_0LA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
