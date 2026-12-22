(* FAR7_060.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 60/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 11%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 12%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (44%uint63, 25%uint63); (46%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (2%uint63, 31%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 32%uint63); (55%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 54%uint63); (2%uint63, 61%uint63); (2%uint63, 56%uint63); (2%uint63, 62%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (30%uint63, 21%uint63); (2%uint63, 39%uint63); (33%uint63, 21%uint63); (2%uint63, 39%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (15%uint63, 3%uint63); (5%uint63, 30%uint63); (10%uint63, 31%uint63); (13%uint63, 32%uint63); (19%uint63, 3%uint63); (14%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (22%uint63, 36%uint63); (20%uint63, 3%uint63); (23%uint63, 37%uint63); (24%uint63, 38%uint63); (21%uint63, 3%uint63); (25%uint63, 3%uint63); (15%uint63, 4%uint63); (24%uint63, 38%uint63); (26%uint63, 3%uint63); (27%uint63, 3%uint63); (15%uint63, 6%uint63); (15%uint63, 7%uint63); (15%uint63, 8%uint63); (28%uint63, 3%uint63); (29%uint63, 3%uint63); (29%uint63, 3%uint63); (15%uint63, 9%uint63); (15%uint63, 11%uint63); (15%uint63, 12%uint63); (15%uint63, 16%uint63); (15%uint63, 16%uint63); (39%uint63, 30%uint63); (40%uint63, 30%uint63); (41%uint63, 30%uint63); (42%uint63, 30%uint63); (43%uint63, 30%uint63); (44%uint63, 30%uint63); (52%uint63, 30%uint63); (57%uint63, 30%uint63); (57%uint63, 30%uint63); (19%uint63, 3%uint63); (19%uint63, 3%uint63); (19%uint63, 3%uint63); (19%uint63, 3%uint63); (19%uint63, 3%uint63); (19%uint63, 3%uint63); (59%uint63, 32%uint63); (60%uint63, 32%uint63); (61%uint63, 32%uint63); (62%uint63, 32%uint63); (63%uint63, 35%uint63); (62%uint63, 32%uint63); (24%uint63, 38%uint63); (19%uint63, 3%uint63); (63%uint63, 35%uint63); (63%uint63, 35%uint63); (63%uint63, 35%uint63); (62%uint63, 32%uint63); (19%uint63, 3%uint63); (62%uint63, 32%uint63); (21%uint63, 3%uint63); (21%uint63, 3%uint63); (21%uint63, 3%uint63); (21%uint63, 3%uint63); (27%uint63, 3%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (54%uint63, 22%uint63); (58%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (47%uint63, 21%uint63); (51%uint63, 21%uint63); (56%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 46%uint63); (2%uint63, 46%uint63); (17%uint63, 21%uint63); (2%uint63, 30%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (2%uint63, 31%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (2%uint63, 48%uint63); (38%uint63, 21%uint63); (2%uint63, 32%uint63); (38%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 32%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (57%uint63, 22%uint63); (58%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 47%uint63); (40%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (42%uint63, 21%uint63); (2%uint63, 56%uint63); (42%uint63, 21%uint63); (2%uint63, 56%uint63); (30%uint63, 21%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 59%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (50%uint63, 21%uint63); (38%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 35%uint63); (53%uint63, 21%uint63); (2%uint63, 37%uint63); (55%uint63, 21%uint63); (2%uint63, 37%uint63); (55%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (19%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 27%uint63); (23%uint63, 10%uint63); (24%uint63, 11%uint63); (4%uint63, 43%uint63); (5%uint63, 44%uint63); (38%uint63, 16%uint63); (39%uint63, 17%uint63); (8%uint63, 45%uint63); (9%uint63, 46%uint63); (40%uint63, 18%uint63); (41%uint63, 19%uint63); (42%uint63, 20%uint63); (42%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (24%uint63, 26%uint63); (9%uint63, 53%uint63); (36%uint63, 27%uint63); (24%uint63, 32%uint63); (24%uint63, 33%uint63); (24%uint63, 34%uint63); (24%uint63, 35%uint63); (9%uint63, 58%uint63); (9%uint63, 59%uint63); (9%uint63, 60%uint63); (9%uint63, 60%uint63); (22%uint63, 47%uint63); (24%uint63, 35%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (48%uint63, 27%uint63); (49%uint63, 27%uint63); (50%uint63, 27%uint63); (51%uint63, 27%uint63); (25%uint63, 44%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (22%uint63, 56%uint63); (22%uint63, 57%uint63); (22%uint63, 63%uint63); (52%uint63, 27%uint63); (28%uint63, 44%uint63); (29%uint63, 44%uint63); (30%uint63, 44%uint63); (31%uint63, 44%uint63); (61%uint63, 27%uint63); (62%uint63, 27%uint63); (62%uint63, 27%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (37%uint63, 44%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 40%uint63); (23%uint63, 10%uint63); (24%uint63, 11%uint63); (4%uint63, 43%uint63); (5%uint63, 44%uint63); (36%uint63, 16%uint63); (37%uint63, 17%uint63); (8%uint63, 45%uint63); (9%uint63, 46%uint63); (38%uint63, 18%uint63); (39%uint63, 19%uint63); (41%uint63, 20%uint63); (41%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (53%uint63, 26%uint63); (52%uint63, 46%uint63); (59%uint63, 46%uint63); (60%uint63, 46%uint63); (61%uint63, 46%uint63); (61%uint63, 46%uint63); (53%uint63, 27%uint63); (53%uint63, 28%uint63); (53%uint63, 29%uint63); (53%uint63, 30%uint63); (53%uint63, 30%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (42%uint63, 40%uint63); (21%uint63, 6%uint63); (22%uint63, 47%uint63); (48%uint63, 40%uint63); (49%uint63, 40%uint63); (50%uint63, 40%uint63); (51%uint63, 40%uint63); (25%uint63, 44%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (22%uint63, 56%uint63); (22%uint63, 57%uint63); (37%uint63, 17%uint63); (21%uint63, 6%uint63); (31%uint63, 44%uint63); (32%uint63, 44%uint63); (33%uint63, 44%uint63); (34%uint63, 44%uint63); (22%uint63, 57%uint63); (37%uint63, 17%uint63); (37%uint63, 17%uint63); (37%uint63, 17%uint63); (22%uint63, 57%uint63); (22%uint63, 57%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (21%uint63, 25%uint63); (27%uint63, 25%uint63); (28%uint63, 25%uint63); (30%uint63, 25%uint63); (31%uint63, 25%uint63); (33%uint63, 25%uint63); (35%uint63, 25%uint63); (39%uint63, 25%uint63); (40%uint63, 25%uint63); (40%uint63, 25%uint63); (50%uint63, 42%uint63); (15%uint63, 37%uint63); (17%uint63, 43%uint63); (63%uint63, 38%uint63); (12%uint63, 24%uint63); (60%uint63, 41%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (17%uint63, 59%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (15%uint63, 49%uint63); (50%uint63, 42%uint63); (60%uint63, 41%uint63); (50%uint63, 42%uint63); (63%uint63, 44%uint63); (16%uint63, 23%uint63); (14%uint63, 22%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (20%uint63, 10%uint63); (12%uint63, 36%uint63); (18%uint63, 26%uint63); (14%uint63, 32%uint63); (17%uint63, 59%uint63); (17%uint63, 59%uint63); (63%uint63, 61%uint63); (63%uint63, 62%uint63); (16%uint63, 29%uint63); (50%uint63, 42%uint63); (15%uint63, 49%uint63); (63%uint63, 62%uint63); (15%uint63, 49%uint63); (63%uint63, 62%uint63); (15%uint63, 49%uint63); (63%uint63, 62%uint63); (15%uint63, 49%uint63); (63%uint63, 62%uint63); (18%uint63, 34%uint63); (40%uint63, 25%uint63); (14%uint63, 51%uint63); (14%uint63, 53%uint63); (28%uint63, 25%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_060_00 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_01 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_02 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_03 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_04 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_05 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_06 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB0LC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB0RC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_07 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_08 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB0RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB0LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_09 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB0RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB0LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_10 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_11 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_12 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_13 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LD_0RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RD_0LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_14 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LD_1RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RD_1LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_15 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_16 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_17 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_18 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_19 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_20 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_21 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_22 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LB1RG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RB1LG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_23 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_24 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0RB_0RA0RB_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_25 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0LC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0RC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_26 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_27 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_28 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD0RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD0LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_29 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_30 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_31 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_32 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LD_0RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RD_0LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_33 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LD_1RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RD_1LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_34 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_35 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_36 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_37 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_38 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_39 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_40 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_41 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LD1RG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RD1LG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_42 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LE0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RE0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_43 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LE0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RE0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_44 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LE1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RE1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_45 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LA1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RA1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_46 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LA1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RA1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_47 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LB1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RB1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_48 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LB1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RB1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_49 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LD1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RD1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_50 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LD1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RD1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_51 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LE_1LE1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RE_1RE1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_52 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC1RD_1RE1LD_0RG0LA_0LD1LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RC1LD_1LE1RD_0LG0RA_0RD1RA_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_53 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0LF_1LA0RG_1LD0RA_0LC1RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0RF_1RA0LG_1RD0LA_0RC1LE_---1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_54 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LC1LD_1RE1LA_0RC0RA_1RG0RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RC1RD_1LE1RA_0LC0LA_1LG0LF_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_55 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RE_1LC1RD_1RA1RF_1LA0LA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LE_1RC1LD_1LA1LF_1RA0RA_---0LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_56 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LA_1LE0RB_0LA0LD_0LE0LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RA_1RE0LB_0RA0RD_0RE0RA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_57 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LA_1LE0RB_0LA0LD_0LE0LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RA_1RE0LB_0RA0RD_0RE0RC_1LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_58 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RE_1RE0LA_1LD1RC_0LA0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LE_1LE0RA_1RD1LC_0RA0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_59 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LA0RF_0LA0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RA0LF_0RA0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_60 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LA1RB_0LA0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RA1LB_0RA0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_61 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LA1RB_1RC0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RA1LB_1LC0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_62 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LD0RF_0LA0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RD0LF_0RA0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_63 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LD1RB_0LA0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RD1LB_0RA0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_64 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_1RE0LA_1LD1RB_1RC0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RD_1LE0RA_1RD1LB_1LC0RB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_65 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD0RD_1RE0RG_---1LA_0LA1LB_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RD0LD_1LE0LG_---1RA_0RA1RB_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_66 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD1RC_1LA1LB_0RG0LA_1LA0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD1LC_1RA1RB_0LG0RA_1RA0RB_---1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_67 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD1RC_1LA1RC_0RG0LA_1LA0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD1LC_1RA1LC_0LG0RA_1RA0RB_---1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_68 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LD0RG_1LE0RA_1LF1LD_1LA1LC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LB_0RD0LG_1RE0LA_1RF1RD_1RA1RC_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_69 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LE_0RE0RG_0LF1RB_1LA0LC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RE_0LE0LG_0RF1LB_1RA0RC_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_70 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LE_0RE0RG_0LF1RB_1LA0LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RE_0LE0LG_0RF1LB_1RA0RC_---1LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_71 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0RG_0RE---_1RF0LC_1LA0LA_0LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0LG_0LE---_1LF0RC_1RA0RA_0RG1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_72 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0RG_0RE---_1RF0LG_1LA0LA_0LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0LG_0LE---_1LF0RG_1RA0RA_0RG1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_73 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0RE_1LE0RG_1RC0LF_0LE0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LD_0RD0LE_1RE0LG_1LC0RF_0RE0RA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_74 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RF_1LE1RG_1RA1LC_---0LE_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LF_1RE1LG_1LA1RC_---0RE_1LA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_75 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD0LF_1LE0RG_0LA1RC_1LB0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD0RF_1RE0LG_0RA1LC_1RB0RE_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_76 : ~halts (TM_from_str "1RB1LF_0RC1RF_1RD0RA_0LE0RG_0LA1LE_1RC0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LF_1LD0LA_0RE0LG_0RA1RE_1LC0RF_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_77 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0LA_1LE0RB_1LF1LF_0LA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0RA_1RE0LB_1RF1RF_0RA0RD_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_78 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0LG_1LE0RB_1LF1LF_0LA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0RG_1RE0LB_1RF1RF_0RA0RD_0LF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_79 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD0LF_1RE---_0RB1LF_1RG1LA_0RG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD0RF_1LE---_0LB1RF_1LG1RA_0LG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_80 : ~halts (TM_from_str "1RB1LF_1LB0RC_0RE0LD_0LC1RG_1RF---_1RG0RA_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RB0LC_0LE0RD_0RC1LG_1LF---_1LG0LA_1RD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_81 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_0RF0LE_1LF1RF_1RG0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD1RB_0LF0RE_1RF1LF_1LG0LE_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_82 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_0RF1RE_---0RA_1RE0RG_1LF1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD1RB_0LF1LE_---0LA_1LE0LG_1RF1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_83 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_0RF1RE_1LF1RF_1RG0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD1RB_0LF1LE_1RF1LF_1LG0LE_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_84 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_0RG1RE_0LC0RA_1LE0RD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD1RB_0LG1LE_0RC0LA_1RE0LD_---0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_060_85 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_1LA1RE_1RG1RC_1LE0RF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD1RB_1RA1LE_1LG1LC_1RE0LF_---1LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_86 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LB_---0RE_0RG0RA_1RG1LB_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LD1RB_---0LE_0LG0LA_1LG1RB_0LD1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_87 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RG1LD_0RE0RA_0RG1RA_1RE1LB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LG1RD_0LE0LA_0LG1LA_1LE1RB_---0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_88 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD1LB_---0RE_---1RF_1RE0RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0RG_1LD1RB_---0LE_---1LF_1LE0LG_1RB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_89 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1RD1RE_1LF0LG_0RB0LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1LD1LE_1RF0RG_0LB0RB_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_90 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1RD1RE_1LF0LG_0RB0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1LD1LE_1RF0RG_0LB0RB_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_91 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_0RE0LG_---1RA_0RG1RF_1RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RB_0LE0RG_---1LA_0LG1LF_1LD0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_92 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_1RE0LC_---0RF_1RA1RG_0RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RB_1LE0RC_---0LF_1LA1LG_0LD0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_93 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE1RD_1RG1RC_1LA1RE_1LE0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE1LD_1LG1LC_1RA1LE_1RE0RA_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_060_94 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RG1RD_1LA1LE_0LD1RC_1LD0LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LG1LD_1RA1RE_0RD1LC_1RD0RA_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_060_95 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RD1LA_1LE0RA_0LA1RF_1RG0LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LD1RA_1RE0LA_0RA1LF_1LG0RC_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_96 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_97 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_98 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_060_99 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
