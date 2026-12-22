(* FAR7_040.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 40/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (31%uint63, 4%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 8%uint63); (35%uint63, 9%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (30%uint63, 55%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (30%uint63, 56%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (31%uint63, 47%uint63); (50%uint63, 23%uint63); (37%uint63, 49%uint63); (20%uint63, 29%uint63); (33%uint63, 6%uint63); (31%uint63, 47%uint63); (35%uint63, 9%uint63); (31%uint63, 47%uint63); (37%uint63, 49%uint63); (12%uint63, 22%uint63); (12%uint63, 22%uint63); (31%uint63, 47%uint63); (12%uint63, 22%uint63); (33%uint63, 6%uint63); (12%uint63, 22%uint63); (19%uint63, 28%uint63); (31%uint63, 47%uint63); (19%uint63, 28%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 3%uint63); (10%uint63, 4%uint63); (9%uint63, 39%uint63); (8%uint63, 13%uint63); (8%uint63, 14%uint63); (8%uint63, 15%uint63); (8%uint63, 16%uint63); (11%uint63, 4%uint63); (12%uint63, 4%uint63); (10%uint63, 5%uint63); (10%uint63, 6%uint63); (10%uint63, 7%uint63); (25%uint63, 43%uint63); (26%uint63, 44%uint63); (27%uint63, 45%uint63); (28%uint63, 46%uint63); (10%uint63, 29%uint63); (10%uint63, 30%uint63); (10%uint63, 31%uint63); (10%uint63, 32%uint63); (35%uint63, 47%uint63); (36%uint63, 48%uint63); (37%uint63, 49%uint63); (37%uint63, 49%uint63); (17%uint63, 4%uint63); (18%uint63, 4%uint63); (19%uint63, 4%uint63); (20%uint63, 4%uint63); (8%uint63, 21%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (8%uint63, 24%uint63); (10%uint63, 38%uint63); (10%uint63, 38%uint63); (33%uint63, 4%uint63); (34%uint63, 4%uint63); (34%uint63, 4%uint63); (8%uint63, 24%uint63); (9%uint63, 40%uint63); (9%uint63, 41%uint63); (9%uint63, 42%uint63); (9%uint63, 50%uint63); (9%uint63, 51%uint63); (9%uint63, 52%uint63); (9%uint63, 53%uint63); (9%uint63, 54%uint63); (9%uint63, 55%uint63); (9%uint63, 56%uint63); (9%uint63, 56%uint63); (9%uint63, 62%uint63); (9%uint63, 57%uint63); (9%uint63, 58%uint63); (9%uint63, 59%uint63); (9%uint63, 60%uint63); (9%uint63, 61%uint63); (9%uint63, 61%uint63); (9%uint63, 42%uint63); (9%uint63, 42%uint63); (9%uint63, 42%uint63); (9%uint63, 42%uint63); (9%uint63, 42%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 3%uint63); (22%uint63, 10%uint63); (9%uint63, 39%uint63); (25%uint63, 42%uint63); (26%uint63, 44%uint63); (27%uint63, 45%uint63); (28%uint63, 46%uint63); (23%uint63, 10%uint63); (24%uint63, 10%uint63); (8%uint63, 4%uint63); (8%uint63, 5%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (36%uint63, 47%uint63); (37%uint63, 48%uint63); (38%uint63, 49%uint63); (38%uint63, 49%uint63); (8%uint63, 14%uint63); (8%uint63, 15%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (22%uint63, 11%uint63); (22%uint63, 12%uint63); (22%uint63, 13%uint63); (29%uint63, 10%uint63); (30%uint63, 10%uint63); (31%uint63, 10%uint63); (32%uint63, 10%uint63); (22%uint63, 18%uint63); (22%uint63, 19%uint63); (22%uint63, 20%uint63); (22%uint63, 21%uint63); (8%uint63, 17%uint63); (22%uint63, 33%uint63); (22%uint63, 33%uint63); (34%uint63, 10%uint63); (35%uint63, 10%uint63); (35%uint63, 10%uint63); (9%uint63, 40%uint63); (9%uint63, 41%uint63); (9%uint63, 43%uint63); (9%uint63, 52%uint63); (9%uint63, 50%uint63); (9%uint63, 53%uint63); (9%uint63, 54%uint63); (9%uint63, 55%uint63); (9%uint63, 56%uint63); (9%uint63, 57%uint63); (9%uint63, 57%uint63); (9%uint63, 51%uint63); (9%uint63, 58%uint63); (9%uint63, 59%uint63); (9%uint63, 60%uint63); (9%uint63, 61%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 58%uint63); (9%uint63, 43%uint63); (9%uint63, 43%uint63); (9%uint63, 43%uint63); (9%uint63, 43%uint63); (9%uint63, 43%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 9%uint63); (4%uint63, 6%uint63); (13%uint63, 29%uint63); (7%uint63, 15%uint63); (8%uint63, 16%uint63); (5%uint63, 21%uint63); (33%uint63, 48%uint63); (34%uint63, 50%uint63); (45%uint63, 11%uint63); (12%uint63, 54%uint63); (10%uint63, 61%uint63); (46%uint63, 51%uint63); (28%uint63, 29%uint63); (35%uint63, 41%uint63); (45%uint63, 17%uint63); (45%uint63, 20%uint63); (18%uint63, 61%uint63); (22%uint63, 54%uint63); (24%uint63, 54%uint63); (19%uint63, 61%uint63); (14%uint63, 58%uint63); (46%uint63, 51%uint63); (37%uint63, 54%uint63); (46%uint63, 51%uint63); (23%uint63, 61%uint63); (43%uint63, 54%uint63); (44%uint63, 54%uint63); (28%uint63, 29%uint63); (45%uint63, 25%uint63); (35%uint63, 41%uint63); (52%uint63, 54%uint63); (63%uint63, 41%uint63); (55%uint63, 29%uint63); (56%uint63, 29%uint63); (34%uint63, 50%uint63); (35%uint63, 41%uint63); (46%uint63, 51%uint63); (26%uint63, 61%uint63); (27%uint63, 61%uint63); (31%uint63, 61%uint63); (45%uint63, 47%uint63); (49%uint63, 54%uint63); (46%uint63, 51%uint63); (46%uint63, 51%uint63); (7%uint63, 15%uint63); (56%uint63, 29%uint63); (42%uint63, 61%uint63); (45%uint63, 38%uint63); (46%uint63, 51%uint63); (45%uint63, 39%uint63); (45%uint63, 40%uint63); (46%uint63, 51%uint63); (52%uint63, 54%uint63); (45%uint63, 20%uint63); (28%uint63, 29%uint63); (28%uint63, 29%uint63); (49%uint63, 54%uint63); (30%uint63, 58%uint63); (52%uint63, 54%uint63); (49%uint63, 54%uint63); (32%uint63, 58%uint63); (53%uint63, 61%uint63); (34%uint63, 50%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (13%uint63, 9%uint63); (14%uint63, 10%uint63); (24%uint63, 19%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (14%uint63, 11%uint63); (14%uint63, 12%uint63); (24%uint63, 21%uint63); (24%uint63, 23%uint63); (24%uint63, 39%uint63); (24%uint63, 40%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (22%uint63, 10%uint63); (32%uint63, 10%uint63); (36%uint63, 10%uint63); (37%uint63, 10%uint63); (29%uint63, 19%uint63); (14%uint63, 26%uint63); (34%uint63, 19%uint63); (5%uint63, 20%uint63); (35%uint63, 19%uint63); (5%uint63, 15%uint63); (14%uint63, 28%uint63); (24%uint63, 47%uint63); (14%uint63, 31%uint63); (24%uint63, 48%uint63); (5%uint63, 16%uint63); (14%uint63, 33%uint63); (24%uint63, 49%uint63); (5%uint63, 25%uint63); (24%uint63, 49%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 27%uint63); (5%uint63, 30%uint63); (14%uint63, 33%uint63); (43%uint63, 19%uint63); (44%uint63, 19%uint63); (45%uint63, 10%uint63); (46%uint63, 10%uint63); (5%uint63, 41%uint63); (5%uint63, 42%uint63); (5%uint63, 38%uint63); (5%uint63, 38%uint63); (51%uint63, 19%uint63); (52%uint63, 19%uint63); (52%uint63, 19%uint63); (46%uint63, 10%uint63); (5%uint63, 50%uint63); (5%uint63, 50%uint63); (14%uint63, 12%uint63); (14%uint63, 12%uint63); (14%uint63, 12%uint63); (14%uint63, 12%uint63); (14%uint63, 12%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (5%uint63, 58%uint63); (5%uint63, 30%uint63); (5%uint63, 59%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (14%uint63, 8%uint63); (15%uint63, 9%uint63); (6%uint63, 5%uint63); (10%uint63, 7%uint63); (19%uint63, 17%uint63); (11%uint63, 16%uint63); (12%uint63, 24%uint63); (13%uint63, 28%uint63); (31%uint63, 21%uint63); (34%uint63, 22%uint63); (40%uint63, 36%uint63); (41%uint63, 37%uint63); (14%uint63, 8%uint63); (14%uint63, 8%uint63); (20%uint63, 23%uint63); (18%uint63, 44%uint63); (49%uint63, 42%uint63); (14%uint63, 8%uint63); (61%uint63, 45%uint63); (29%uint63, 44%uint63); (32%uint63, 44%uint63); (54%uint63, 38%uint63); (56%uint63, 33%uint63); (34%uint63, 62%uint63); (25%uint63, 50%uint63); (34%uint63, 63%uint63); (57%uint63, 35%uint63); (49%uint63, 42%uint63); (27%uint63, 53%uint63); (14%uint63, 8%uint63); (49%uint63, 42%uint63); (10%uint63, 26%uint63); (14%uint63, 8%uint63); (10%uint63, 30%uint63); (51%uint63, 28%uint63); (52%uint63, 28%uint63); (60%uint63, 58%uint63); (34%uint63, 63%uint63); (14%uint63, 8%uint63); (14%uint63, 8%uint63); (52%uint63, 28%uint63); (61%uint63, 45%uint63); (57%uint63, 47%uint63); (55%uint63, 44%uint63); (61%uint63, 45%uint63); (10%uint63, 48%uint63); (39%uint63, 53%uint63); (14%uint63, 8%uint63); (43%uint63, 23%uint63); (41%uint63, 37%uint63); (41%uint63, 37%uint63); (46%uint63, 23%uint63); (61%uint63, 45%uint63); (49%uint63, 42%uint63); (19%uint63, 17%uint63); (19%uint63, 17%uint63); (60%uint63, 58%uint63); (49%uint63, 42%uint63); (61%uint63, 45%uint63); (14%uint63, 8%uint63); (32%uint63, 44%uint63); (32%uint63, 44%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_040_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RG1LD_1RA0LF_1LF1RA_0LA0RC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RD_1LG1RD_1LA0RF_1RF1LA_0RA0LC_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RG0LD_1RE1LD_1RA0RF_0RC0LB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LG0RD_1LE1RD_1LA0LF_0LC0RB_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LB_1RA1LC_1LB0RF_1RG0RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RB_1LA1RC_1RB0LF_1LG0LE_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LB_1RA1LC_1LB0RF_1RG0RF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RB_1LA1RC_1RB0LF_1LG0LF_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_05 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LF0RD_0RG0RE_1RC0LF_1RA1LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RF0LD_0LG0LE_1LC0RF_1LA1RB_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD0LB_---1RA_0LA0RF_0RC1RG_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD0RB_---1LA_0RA0LF_0LC1LG_0LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD0LB_0RC0RA_1LC0RF_0RG1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD0RB_0LC0LA_1RC0LF_0LG1LA_---0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_08 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LB1LD_0RG0RA_0RE0RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_1RB1RD_0LG0LA_0LE0LC_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RD0LB_1RA1RD_0LE1RF_1RC---_1RE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1RG_0LD0RB_1LA1LD_0RE1LF_1LC---_1LE0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0LD0LB_1RG---_0RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_0RD0RB_1LG---_0LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0LD0LB_1RG---_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_0RD0RB_1LG---_0LD0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0LD0LB_1RG---_0RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_0RD0RB_1LG---_0LD1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0LD0LB_1RG---_0RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_0RD0RB_1LG---_0LD1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0LG0LB_1RG---_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_0RG0RB_1LG---_0LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_1LA0LB_1RG---_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RA0LF_1RA0RB_1LG---_0LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LE1LD_0LC0LG_1RF0RE_---1RA_1LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RE1RD_0RC0RG_1LF0LE_---1LA_1RB1RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LE1LD_0LC0LG_1RF0RE_---1RA_1LB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RE1RD_0RC0RG_1LF0LE_---1LA_1RB1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_18 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LF1LD_1RA0RF_1RA0RE_0RG0LB_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RF1RD_1LA0LF_1LA0LE_0LG0RB_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LB_1LD0LA_0RF1LB_1RG1RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LD_1RA0RB_1RD0RA_0LF1RB_1LG1LD_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_20 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LE1LA_0RB1RC_0RG0LF_0LD0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LD_1RE1RA_0LB1LC_0LG0RF_0RD0RD_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_21 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LD_0RG0RF_1RD1RB_0RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RD_0LG0LF_1LD1LB_0LD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA0LG_0LC0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA0RG_0RC0RC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_23 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA0LG_0LC0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA0RG_0RC0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_24 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA0LG_0LC0RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA0RG_0RC0LD_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_25 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA0LG_0LC0RD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA0RG_0RC0LD_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_26 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA0LG_1RD0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA0RG_1LD0RC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_27 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA1LG_0LC0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA1RG_0RC0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_28 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LA0LD_1LA1LF_1RA1LG_1RD0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RA0RD_1RA1RF_1LA1RG_1LD0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_29 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1RA0LB_0LE0RF_1RG---_1RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1LA0RB_0RE0LF_1LG---_1LD0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_30 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RA0LG_0LC0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RD_1RA1RF_1LA0RG_0RC0RC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_31 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RA0LG_0LC0RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RD_1RA1RF_1LA0RG_0RC0LD_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_32 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RA0LG_1RD0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RD_1RA1RF_1LA0RG_1LD0RC_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_33 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0LE0LF_1RA0RG_0LA0LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_0RE0RF_1LA0LG_0RA0RA_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_34 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB1LF_1RA0RE_1RG0RC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA1RD_0RB1RF_1LA0LE_1LG0LC_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_35 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE0LC_1RA1RF_0LA1LF_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE0RC_1LA1LF_0RA1RF_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_36 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_1LE1RB_1RA0LB_1RA1LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RF0RD_1RE1LB_1LA0RB_1LA1RA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_37 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0LA_0RF1RF_0LA1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0RA_0LF1LF_0RA1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_38 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0LE_0RF1RF_0LA1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0RE_0LF1LF_0RA1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_39 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0LA_0RF1RF_0LA1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0RA_0LF1LF_0RA1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_40 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0LE_0RF1RF_0LA1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0RE_0LF1LF_0RA1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_41 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0LD_0LE1LB_1LF0RA_1LA0RD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE0RD_0RE1RB_1RF0LA_1RA0LD_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_42 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0LD_0LE1LB_1LF0RA_1LA1LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE0RD_0RE1RB_1RF0LA_1RA1RC_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_43 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0RD_---0RC_0RF0LE_0LB1LA_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE0LD_---0LC_0LF0RE_0RB1RA_1RF0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_44 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LB_---0LE_1RA1LF_1RA0LA_0RC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RB_---0RE_1LA1RF_1LA0RA_0LC0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_45 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RA_1LE0LG_0LA1LF_1RC1LD_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LA_1RE0RG_0RA1RF_1LC1RD_0RA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_46 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RA_1LE0LG_0LA1LF_1RC1LD_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LA_1RE0RG_0RA1RF_1LC1RD_1LC0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_47 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_0LA1LG_1LF0RB_0LD0LE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_0RA1RG_1RF0LB_0RD0RE_0LA1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_48 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG0LD_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG0RD_1RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_49 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG0LD_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG0RD_1RC1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_50 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG1RF_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG1LF_1RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_51 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LB1LD_1RA0RF_0LF---_1RD1LG_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RB1RD_1LA0LF_0RF---_1LD1RG_0RF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_52 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_0LF1LB_1RA0RG_1LB0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB0LE_0RF1RB_1LA0LG_1RB0RC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_53 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_0LF1LB_1RA1RG_1LB0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB0LE_0RF1RB_1LA1LG_1RB0RC_1LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_54 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RA_0RC1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB1LA_0LC1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_55 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RF_1LB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB1LF_1RB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_56 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD1RF_1LB1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD1LF_1RB1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_57 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD1RF_1RA0LE_1LC0RD_---1RG_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD1LF_1LA0RE_1RC0LD_---1LG_0RB0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_58 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_1LE1LA_1RF0LB_0LD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LA_1RE1RA_1LF0RB_0RD0LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_59 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD---_0RE1LA_1LF0RA_0LB0RD_0LF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD---_0LE1RA_1RF0LA_0RB0LD_0RF1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_60 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LE_0RC0LD_1LB1RF_0RA---_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RE_0LC0RD_1RB1LF_0LA---_0RA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_61 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LE_1LB0LD_1LB1RF_0RA---_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RE_1RB0RD_1RB1LF_0LA---_0RA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_62 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RA_1LF1LC_---0RB_1LB0LF_0LF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1LA_1RF1RC_---0LB_1RB0RF_0RF0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_63 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RF_1RA0LE_1LC0RD_---0RG_1LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1LF_1LA0RE_1RC0LD_---0LG_1RA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_64 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD---_1LE0LG_1LF0RA_0LB1RD_0LF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD---_1RE0RG_1RF0LA_0RB1LD_0RF1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_65 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE0LE_0LB0LF_---1LB_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE0RE_0RB0RF_---1RB_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_66 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LB_1RE1RG_1LF0LE_1LC1LE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_0LD0RB_1LE1LG_1RF0RE_1RC1RE_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_67 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LE_1LF0LC_0LD0RG_0LA0RD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RE_1RF0RC_0RD0LG_0RA0LD_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_68 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_1LA0LC_0LF0LG_0LE0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LB_1RA0RC_0RF0RG_0RE0LA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_69 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_1LA0LC_0LF1LG_0LE0RA_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LB_1RA0RC_0RF1RG_0RE0LA_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_70 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0RG_1LE1RB_0RF1LE_1LC1LF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0LG_1RE1LB_0LF1RE_1RC1RF_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_71 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0RG_1LE1RB_0RF1LF_1LC1LF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0LG_1RE1LB_0LF1RF_1RC1RF_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_72 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RG_1LE1LB_0LB0LF_0LD0RF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD1LG_1RE1RB_0RB0RF_0RD0LF_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_73 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RG_1LE1LB_0LB0LF_0LD1LE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD1LG_1RE1RB_0RB0RF_0RD1RE_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_74 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD1RF_1LB1LE_1LE1LC_0RG1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD1LF_1RB1RE_1RE1RC_0LG1LA_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_75 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD1RF_1LB1LE_1LE1LC_0RG1RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD1LF_1RB1RE_1RE1RC_0LG1LA_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_76 : ~halts (TM_from_str "1RB0RE_1RC0RB_0RD0RG_1LD1RA_---1LF_1LG0LB_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LB_0LD0LG_1RD1LA_---1RF_1RG0RB_1RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_77 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RC_1RG0LE_1LD1RF_0LD---_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0LC_1LG0RE_1RD1LF_0RD---_1LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_78 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1LC_1LE0LC_1LF0RF_1RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1RC_1RE0RC_1RF0LF_1LG0RE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_79 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD1RC_1LE1RF_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LC_0LD1LC_1RE1LF_1RF1RE_0LG0RE_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_80 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LG_0RD0LE_1RA1LF_0LE0LA_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RG_0LD0RE_1LA1RF_0RE0RA_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_81 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LG_0RD0LE_1RA1LF_0LE0LA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RG_0LD0RE_1LA1RF_0RE0RA_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_82 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LG_0RD0LE_1RA1LF_1RG0LA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RG_0LD0RE_1LA1RF_1LG0RA_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_040_83 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0RC_0LE1RC_0RF0LD_1RG---_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0LC_0RE1LC_0LF0RD_1LG---_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_84 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LG_0LA0LE_1RA1LF_0LE0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RG_0RA0RE_1LA1RF_0RE0LG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_85 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LG_0LA0RE_1RA1LF_0LE0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RG_0RA0LE_1LA1RF_0RE0LG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_040_86 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RB_1RA0LE_0LD1LC_0LG0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0LB_1LA0RE_0RD1RC_0RG0RF_0LC---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_87 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RG_0LF0LE_1RA0LF_1LE0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0LG_0RF0RE_1LA0RF_1RE0RC_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_88 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RG_1LA1LE_0LC1LD_---0RG_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0LG_1RA1RE_0RC1RD_---0LG_1LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_89 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0LF_0LE1LE_1RA0LC_1LC0RB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RD0RF_0RE1RE_1LA0RC_1RC0LB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_90 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LG_---0LE_1RA1LF_0LE0LA_0LE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RG_---0RE_1LA1RF_0RE0RA_0RE1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_91 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LG_---0LE_1RA1LF_1RG0LA_0LE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RG_---0RE_1LA1RF_1LG0RA_0RE1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_92 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LG_---0RE_1RA1LF_0LE0LA_0LE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RG_---0LE_1LA1RF_0RE0RA_0RE1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_93 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RB_0LA1RE_1RF1LE_---1LG_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LB_0RA1LE_1LF1RE_---1RG_0LD0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_94 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RB_1LE0LD_1RF0LC_---0RA_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LB_1RE0RD_1LF0RC_---0LA_1LB0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_95 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1LE0LD_0RF0LC_---1LA_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1RE0RD_0LF0RC_---1RA_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_96 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1LE0LD_0RF0LC_---1LG_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1RE0RD_0LF0RC_---1RG_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_040_97 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1LE0LD_1RF0LC_---0RG_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1RE0RD_1LF0RC_---0LG_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_98 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RA_1LB1LD_1RA0RF_0RD1LD_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LA_1RB1RD_1LA0LF_0LD1RD_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_040_99 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RA_1LB1LD_1RA0RF_0RD1LF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LA_1RB1RD_1LA0LF_0LD1RF_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
