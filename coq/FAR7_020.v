(* FAR7_020.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 20/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 11%uint63); (13%uint63, 3%uint63); (5%uint63, 24%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (8%uint63, 28%uint63); (9%uint63, 29%uint63); (26%uint63, 10%uint63); (27%uint63, 12%uint63); (14%uint63, 33%uint63); (4%uint63, 56%uint63); (16%uint63, 34%uint63); (13%uint63, 39%uint63); (30%uint63, 15%uint63); (18%uint63, 36%uint63); (31%uint63, 17%uint63); (20%uint63, 37%uint63); (32%uint63, 19%uint63); (25%uint63, 38%uint63); (35%uint63, 23%uint63); (13%uint63, 40%uint63); (13%uint63, 41%uint63); (25%uint63, 38%uint63); (4%uint63, 58%uint63); (35%uint63, 23%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (4%uint63, 61%uint63); (4%uint63, 63%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (13%uint63, 46%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (13%uint63, 46%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (50%uint63, 24%uint63); (51%uint63, 24%uint63); (52%uint63, 24%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63); (27%uint63, 12%uint63); (27%uint63, 12%uint63); (27%uint63, 12%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (47%uint63, 29%uint63); (48%uint63, 29%uint63); (49%uint63, 29%uint63); (4%uint63, 56%uint63); (27%uint63, 12%uint63); (4%uint63, 56%uint63); (22%uint63, 62%uint63); (27%uint63, 12%uint63); (4%uint63, 56%uint63); (57%uint63, 29%uint63); (4%uint63, 56%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 60%uint63); (9%uint63, 61%uint63); (21%uint63, 7%uint63); (24%uint63, 10%uint63); (2%uint63, 16%uint63); (2%uint63, 18%uint63); (27%uint63, 11%uint63); (35%uint63, 12%uint63); (43%uint63, 13%uint63); (45%uint63, 14%uint63); (49%uint63, 15%uint63); (50%uint63, 17%uint63); (19%uint63, 61%uint63); (50%uint63, 17%uint63); (20%uint63, 61%uint63); (2%uint63, 34%uint63); (2%uint63, 42%uint63); (2%uint63, 22%uint63); (23%uint63, 61%uint63); (2%uint63, 30%uint63); (2%uint63, 26%uint63); (2%uint63, 36%uint63); (25%uint63, 61%uint63); (2%uint63, 29%uint63); (2%uint63, 40%uint63); (28%uint63, 61%uint63); (32%uint63, 61%uint63); (2%uint63, 48%uint63); (2%uint63, 53%uint63); (31%uint63, 61%uint63); (56%uint63, 61%uint63); (2%uint63, 33%uint63); (39%uint63, 61%uint63); (2%uint63, 52%uint63); (37%uint63, 61%uint63); (2%uint63, 54%uint63); (46%uint63, 61%uint63); (2%uint63, 52%uint63); (57%uint63, 61%uint63); (2%uint63, 38%uint63); (41%uint63, 61%uint63); (2%uint63, 44%uint63); (2%uint63, 55%uint63); (41%uint63, 61%uint63); (51%uint63, 61%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (2%uint63, 55%uint63); (51%uint63, 61%uint63); (58%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (21%uint63, 62%uint63); (21%uint63, 63%uint63); (24%uint63, 10%uint63); (24%uint63, 10%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 52%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 4%uint63); (24%uint63, 7%uint63); (5%uint63, 10%uint63); (5%uint63, 11%uint63); (27%uint63, 21%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (6%uint63, 19%uint63); (6%uint63, 23%uint63); (28%uint63, 39%uint63); (32%uint63, 41%uint63); (30%uint63, 53%uint63); (31%uint63, 54%uint63); (6%uint63, 34%uint63); (6%uint63, 36%uint63); (33%uint63, 59%uint63); (8%uint63, 12%uint63); (37%uint63, 60%uint63); (27%uint63, 62%uint63); (42%uint63, 46%uint63); (8%uint63, 13%uint63); (5%uint63, 40%uint63); (43%uint63, 49%uint63); (37%uint63, 60%uint63); (5%uint63, 44%uint63); (5%uint63, 63%uint63); (48%uint63, 58%uint63); (5%uint63, 50%uint63); (5%uint63, 51%uint63); (5%uint63, 63%uint63); (5%uint63, 57%uint63); (8%uint63, 22%uint63); (52%uint63, 61%uint63); (8%uint63, 25%uint63); (5%uint63, 57%uint63); (52%uint63, 61%uint63); (24%uint63, 14%uint63); (6%uint63, 45%uint63); (24%uint63, 15%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (6%uint63, 47%uint63); (8%uint63, 29%uint63); (24%uint63, 18%uint63); (8%uint63, 35%uint63); (5%uint63, 63%uint63); (24%uint63, 20%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (5%uint63, 63%uint63); (27%uint63, 62%uint63); (27%uint63, 62%uint63); (8%uint63, 38%uint63); (8%uint63, 38%uint63); (6%uint63, 56%uint63); (24%uint63, 26%uint63); (27%uint63, 62%uint63); (27%uint63, 62%uint63); (24%uint63, 26%uint63); (27%uint63, 62%uint63); (6%uint63, 36%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (29%uint63, 7%uint63); (47%uint63, 8%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (12%uint63, 28%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (11%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (12%uint63, 43%uint63); (15%uint63, 44%uint63); (15%uint63, 45%uint63); (15%uint63, 46%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (15%uint63, 52%uint63); (13%uint63, 53%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63); (16%uint63, 58%uint63); (11%uint63, 60%uint63); (47%uint63, 54%uint63); (47%uint63, 55%uint63); (47%uint63, 55%uint63); (16%uint63, 59%uint63); (16%uint63, 59%uint63); (14%uint63, 42%uint63); (61%uint63, 9%uint63); (61%uint63, 9%uint63); (62%uint63, 48%uint63); (63%uint63, 49%uint63); (63%uint63, 50%uint63); (63%uint63, 50%uint63); (12%uint63, 43%uint63); (11%uint63, 60%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (31%uint63, 4%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 7%uint63); (35%uint63, 9%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (43%uint63, 42%uint63); (20%uint63, 29%uint63); (35%uint63, 9%uint63); (54%uint63, 23%uint63); (30%uint63, 3%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (37%uint63, 40%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (33%uint63, 6%uint63); (37%uint63, 40%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (43%uint63, 42%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (43%uint63, 42%uint63); (32%uint63, 47%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (23%uint63, 3%uint63); (17%uint63, 7%uint63); (8%uint63, 13%uint63); (29%uint63, 6%uint63); (24%uint63, 11%uint63); (10%uint63, 35%uint63); (38%uint63, 9%uint63); (32%uint63, 31%uint63); (52%uint63, 12%uint63); (14%uint63, 51%uint63); (54%uint63, 31%uint63); (39%uint63, 25%uint63); (61%uint63, 19%uint63); (17%uint63, 16%uint63); (30%uint63, 35%uint63); (29%uint63, 18%uint63); (24%uint63, 20%uint63); (54%uint63, 31%uint63); (26%uint63, 51%uint63); (17%uint63, 22%uint63); (41%uint63, 35%uint63); (23%uint63, 15%uint63); (29%uint63, 27%uint63); (49%uint63, 60%uint63); (61%uint63, 36%uint63); (24%uint63, 37%uint63); (17%uint63, 33%uint63); (23%uint63, 21%uint63); (52%uint63, 47%uint63); (44%uint63, 51%uint63); (29%uint63, 46%uint63); (59%uint63, 35%uint63); (32%uint63, 53%uint63); (39%uint63, 63%uint63); (54%uint63, 31%uint63); (43%uint63, 51%uint63); (23%uint63, 28%uint63); (38%uint63, 34%uint63); (17%uint63, 45%uint63); (52%uint63, 62%uint63); (32%uint63, 53%uint63); (61%uint63, 58%uint63); (61%uint63, 48%uint63); (59%uint63, 35%uint63); (24%uint63, 37%uint63); (54%uint63, 31%uint63); (54%uint63, 31%uint63); (38%uint63, 42%uint63); (17%uint63, 55%uint63); (39%uint63, 63%uint63); (23%uint63, 40%uint63); (44%uint63, 51%uint63); (29%uint63, 46%uint63); (59%uint63, 35%uint63); (32%uint63, 53%uint63); (54%uint63, 31%uint63); (54%uint63, 31%uint63); (52%uint63, 62%uint63); (49%uint63, 60%uint63); (23%uint63, 50%uint63); (54%uint63, 31%uint63); (49%uint63, 60%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_020_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LA_0LB0RG_1LF---_1LC0LF_0RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0RA_0RB0LG_1RF---_1RC0RF_0LD1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RB_1LA1LE_0LA0RF_---0RG_0LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0LB_1RA1RE_0RA0LF_---0LG_0RB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD0RB_1LE1RD_1LA0LC_1RG0RD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_0LD0LB_1RE1LD_1RA0RC_1LG0LD_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LA_0LC0LE_1LD0RF_0RG---_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RA_0RC0RE_1RD0LF_0LG---_1LA1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LA_1LF0RE_1RD0RG_1RB0LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RA_1RF0LE_1LD0LG_1LB0RC_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LE0RD_0LC0RB_0RE0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1RE0LD_0RC0LB_0LE0LG_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LE0RD_0LC0RB_0RE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1RE0LD_0RC0LB_0LE1LG_0RE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LG_1RE1LE_1LC0RA_---1RG_0RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RG_1LE1RE_1RC0LA_---1LG_0LD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LE0RD_1LC1LF_0RG0LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RE0LD_1RC1RF_0LG0RC_---1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LE1RD_1LF1LC_0RG0LC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RE1LD_1RF1RC_0LG0RC_---1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LE1RD_1LF1LC_1RG0LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RE1LD_1RF1RC_1LG0RC_---1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0RA1LE_0LA0LB_1RE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LE_0LA1RE_0RA0RB_1LE0LG_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0RA1LE_0LA0LB_1RE0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LE_0LA1RE_0RA0RB_1LE0LG_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0RA1LE_0LA0LB_1RE0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LE_0LA1RE_0RA0RB_1LE0LG_1RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0RA1LE_0LA0LB_1RE0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LE_0LA1RE_0RA0RB_1LE0LG_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0RG1LE_0LA0LB_1RE0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LE_0LG1RE_0RA0RB_1LE0LG_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_16 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0LC1LE_0LD0RF_1RB0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LF_0RC1RE_0RD0LF_1LB0LG_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1LE0RD_1LC0RA_0LF0LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LG_1RE0LD_1RC0LA_0RF0RE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LF_0LC1LE_0LD0LA_1RA0RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RF_0RC1RE_0RD0RA_1LA0LG_---0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LG_0LC1LE_0LD0LA_1RA---_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RG_0RC1RE_0RD0RA_1LA---_1LA0LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_20 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RD_0LE0LB_0LC1LG_0RA---_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LD_0RE0RB_0RC1RG_0LA---_0RA0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_0LF0LE_1LD1LA_1RA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LA_0RF0RE_1RD1RA_1LA0LG_1LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_22 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RC_0RE0LA_1LA1RA_0RB0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LC_0LE0RA_1RA1LA_0LB0LG_1LE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RC_1LA1LE_0LC1LE_0RG0LG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LC_1RA1RE_0RC1RE_0LG0RG_---0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_0LA1LC_---1RA_0RG1LA_0RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_0RA1RC_---1LA_0LG1RA_0LB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_25 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_0RB0LA_1RB1RE_0RA1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_0LB0RA_1LB1LE_0LA1LG_1LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_26 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_0RB0LA_1RB1RE_0RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_0LB0RA_1LB1LE_0LB1LG_1LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_27 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_1LE0LE_1RB0LC_0RA0RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LG_1RE0RE_1LB0RC_0LA0LE_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_28 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_1LF0LE_0LC1LD_1RB0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LG_1RF0RE_0RC1RD_1LB0LA_1LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_29 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0LA_1LE0RC_1LA0LE_0RA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0RA_1RE0LC_1RA0RE_0LA1LG_0LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_30 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RG_1LA0LE_1RE0LC_1LB0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LG_1RA0RE_1LE0RC_1RB0RF_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_31 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_1RF1LE_0LD0LF_0RG0RD_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA---_1LF1RE_0RD0RF_0LG0LD_1LA0LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_32 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RA_1RF0LE_1LA0LC_0RF1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LA_1LF0RE_1RA0RC_0LF1LA_0LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_33 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD1RE_1LC0RC_0RD1LF_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD1LE_1RC0LC_0LD1RF_1RA0RF_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_34 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA0RD_1RE---_1LA0RF_1LG1RC_0LG1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA0LD_1LE---_1RA0LF_1RG1LC_0RG1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_35 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE0RD_1LA0RF_1LA1LD_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LE0LD_1RA0LF_1RA1RD_1LG1LC_---0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_36 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LA1LA_1RA0RE_1LC0RF_0RG---_0RB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RA1RA_1LA0LE_1RC0LF_0LG---_0LB1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_37 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LF1LA_0RE1RG_1LC0RF_1RB0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RF1RA_0LE1LG_1RC0LF_1LB0RF_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_38 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LF1LA_0RE1RG_1LC0RF_1RB0LF_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RF1RA_0LE1LG_1RC0LF_1LB0RF_1LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_39 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LC_0RG1RE_0RF1LB_1LB1RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA1RC_0LG1LE_0LF1RB_1RB1LA_---1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_40 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LG1LA_1RE0LA_1LD1RF_0RG---_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RG1RA_1LE0RA_1RD1LF_0LG---_1LA0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_41 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LE0RD_1RE---_1LA0RB_1RG1RA_0RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RE0LD_1LE---_1RA0LB_1LG1LA_0LC1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_42 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_1RA1RD_0LA1LA_0RG---_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_1LA1LD_0RA1RA_0LG---_0RB1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_43 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_1RA1RD_0LB1LA_0RG---_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_1LA1LD_0RB1RA_0LG---_0RB1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_44 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_1RA1RD_0LC1LA_0RG---_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_1LA1LD_0RC1RA_0LG---_0RB1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_45 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_1RA1RD_0RG1LA_0RG---_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_1LA1LD_0LG1RA_0LG---_0RB1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_46 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD1LB_1LA0LE_1LD0LG_---1RG_1RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LD1RB_1RA0RE_1RD0RG_---1LG_1LC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_47 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_1LB1RG_1LA0LB_1RC0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LE0RD_1RB1LG_1RA0RB_1LC0LD_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_48 : ~halts (TM_from_str "1RB0LE_0LC1LA_0RD1RC_0LE1RG_1LF0RC_0LA0RB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1RA_0LD1LC_0RE1LG_1RF0LC_0RA0LB_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_49 : ~halts (TM_from_str "1RB0LE_0LC1LB_1LD0LC_1RE0RF_1LA0RD_1RG0RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1RB_1RD0RC_1LE0LF_1RA0LD_1LG0LD_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_50 : ~halts (TM_from_str "1RB0LE_0LC1LD_1RE1LA_---0LC_1RF0RC_1RG0RB_1LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1RD_1LE1RA_---0RC_1LF0LC_1LG0LB_1RD0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_51 : ~halts (TM_from_str "1RB0LE_0LC1LD_1RE1LA_---0LC_1RF0RC_1RG0RB_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1RD_1LE1RA_---0RC_1LF0LC_1LG0LB_1RE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_52 : ~halts (TM_from_str "1RB0LE_0LC1LF_0RD1RC_0LE1RG_1LA0RC_---0LA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1RF_0LD1LC_0RE1LG_1RA0LC_---0RA_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_53 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RD1LB_1LE1RC_0LF---_1LG0LG_0RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LD_0LD1RB_1RE1LC_0RF---_1RG0RG_0LG0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_54 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE1LD_0RB0RE_1LA0LF_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE1RD_0LB0LE_1RA0RF_0LC0LG_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_55 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE1RD_0RB0RE_1LA0LF_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE1LD_0LB0LE_1RA0RF_0LC0LG_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_56 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_1LE0LG_1LA1LD_1RG0RB_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LF_---1RD_1RE0RG_1RA1RD_1LG0LB_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_57 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RC_1LA0RA_0LD1LD_0RG0RC_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD0LC_1RA0LA_0RD1RD_0LG0LC_1RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_58 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RC_1LA0RA_0LD1LD_1RG0RC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD0LC_1RA0LA_0RD1RD_1LG0LC_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_59 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RC_1LA0RA_0LD1LD_1RG0RC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD0LC_1RA0LA_0RD1RD_1LG0LC_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_020_60 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD0LC_1LA0RA_1LF0RA_1RF1RC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD0RC_1RA0LA_1RF0LA_1LF1LC_0LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_61 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE1RD_0RE1LF_1LC0RC_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0RC1LG_1LE1LD_0LE1RF_1RC0LC_1RA0RF_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_62 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1LE1LG_1LF0RA_0RG0LC_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LF_1RE1RG_1RF0LA_0LG0RC_0RA1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_63 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RA_1RE0RG_0LF0LA_1LG1LF_0LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LA_1LE0LG_0RF0RA_1RG1RF_0RA1RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_64 : ~halts (TM_from_str "1RB0LE_0RC---_1LC1RD_1LE0LD_0LA0RF_0RG0RE_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1RC1LD_1RE0RD_0RA0LF_0LG0LE_0RA1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_65 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RA_0RE1RF_1LF1RD_0LG0LF_1RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LA_0LE1LF_1RF1LD_0RG0RF_1LB1RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_66 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA0LC_1LC1LD_1RD0RG_0RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA0RC_1RC1RD_1LD0LG_0LC1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_67 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RF_0LC1LC_0RD1RG_1LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1RF_0RA0LF_0RC1RC_0LD1LG_1RA1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_68 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0RE0RD_1LG1RF_1RD0RA_1LE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_0LE0LD_1RG1LF_1LD0LA_1RE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_69 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LG_0RE0RF_1LF0RC_0LA1LG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RG_0LE0LF_1RF0LC_0RA1RG_0LA0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_70 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_0RE0RF_1LF0RC_0LA1LG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_0LE0LF_1RF0LC_0RA1RG_0LA0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_71 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_0LA0LF_1LD0LE_0LG0RB_1LE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LF_0RA0RF_1RD0RE_0RG0LB_1RE1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_72 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LB1LD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RB1RD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_73 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LF_0RE0RF_1LF0RG_1LA0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RF_0LE0LF_1RF0LG_1RA0RA_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_74 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1RG_1RE0RE_1LA0LF_0RB0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD1LG_1LE0LE_1RA0RF_0LB0LG_1LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_75 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LB1LD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RB1RD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_76 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0LB_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0RB_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_77 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1LD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD1RD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_78 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD1LD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_79 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0RA_1LA1RE_1LF0RG_0LA0LB_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0LA_1RA1LE_1RF0LG_0RA0RB_0RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_80 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0RA_1LA1RE_1LF0RG_0LA0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0LA_1RA1LE_1RF0LG_0RA0RB_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_81 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0RA_1LA1RG_1LF0RC_0LA0LB_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0LA_1RA1LG_1RF0LC_0RA0RB_1RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_82 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_0RA1RA_1LF0RB_0LA0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_0LA1LA_1RF0LB_0RA0RE_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_83 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RG_0RA1RA_1LF0RB_0LA1LD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LG_0LA1LA_1RF0LB_0RA1RD_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_84 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LB1LD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RB1RD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_85 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1LB_1RC0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1RB_1LC0RG_1LF1RD_1LG---_0LA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_86 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RF_0LA0LC_1LC1LD_1RD0RB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LF_0RA0RC_1RC1RD_1LD0LB_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_87 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0RE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_020_88 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LE_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0RE_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_89 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_90 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RE_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LE_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_91 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LF_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_020_92 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LF_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_93 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE0RE_0LF0RG_1LA0LB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE0LE_0RF0LG_1RA0RB_1RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_94 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE0RE_0LF1RG_1LA0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE0LE_0RF1LG_1RA0RB_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_95 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE0RG_0LF0RF_1LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE0LG_0RF0LF_1RA0RB_0RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_96 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1LA_0LF0RG_1LA0LB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1RA_0RF0LG_1RA0RB_1RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_97 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1LA_0LF0RG_1LA0LB_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1RA_0RF0LG_1RA0RB_1RC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_98 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1LA_0LF1RG_1LA0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1RA_0RF1LG_1RA0RB_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_020_99 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1LB_0LF0RG_1LA0LB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1RB_0RF0LG_1RA0RB_1RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
