(* FAR7_013.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 13/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (38%uint63, 30%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (42%uint63, 34%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (45%uint63, 37%uint63); (45%uint63, 37%uint63); (11%uint63, 48%uint63); (11%uint63, 50%uint63); (11%uint63, 51%uint63); (11%uint63, 53%uint63); (11%uint63, 55%uint63); (11%uint63, 57%uint63); (11%uint63, 59%uint63); (11%uint63, 59%uint63); (11%uint63, 52%uint63); (11%uint63, 52%uint63); (49%uint63, 23%uint63); (11%uint63, 5%uint63); (54%uint63, 23%uint63); (56%uint63, 23%uint63); (20%uint63, 29%uint63); (58%uint63, 23%uint63); (11%uint63, 5%uint63); (60%uint63, 23%uint63); (11%uint63, 5%uint63); (61%uint63, 23%uint63); (11%uint63, 5%uint63); (61%uint63, 23%uint63); (11%uint63, 5%uint63); (11%uint63, 5%uint63); (46%uint63, 27%uint63); (47%uint63, 27%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 22%uint63); (8%uint63, 23%uint63); (2%uint63, 7%uint63); (10%uint63, 24%uint63); (2%uint63, 9%uint63); (12%uint63, 25%uint63); (2%uint63, 11%uint63); (14%uint63, 26%uint63); (2%uint63, 13%uint63); (16%uint63, 27%uint63); (2%uint63, 15%uint63); (18%uint63, 47%uint63); (2%uint63, 17%uint63); (20%uint63, 49%uint63); (2%uint63, 19%uint63); (20%uint63, 49%uint63); (2%uint63, 19%uint63); (28%uint63, 21%uint63); (29%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (57%uint63, 27%uint63); (58%uint63, 27%uint63); (58%uint63, 27%uint63); (2%uint63, 42%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (51%uint63, 25%uint63); (2%uint63, 50%uint63); (52%uint63, 25%uint63); (2%uint63, 50%uint63); (53%uint63, 25%uint63); (55%uint63, 21%uint63); (54%uint63, 25%uint63); (55%uint63, 21%uint63); (54%uint63, 25%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (2%uint63, 63%uint63); (20%uint63, 49%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (38%uint63, 23%uint63); (39%uint63, 23%uint63); (40%uint63, 23%uint63); (41%uint63, 23%uint63); (43%uint63, 23%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 39%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (48%uint63, 23%uint63); (50%uint63, 24%uint63); (52%uint63, 25%uint63); (54%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (45%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 38%uint63); (4%uint63, 36%uint63); (4%uint63, 39%uint63); (4%uint63, 37%uint63); (4%uint63, 40%uint63); (4%uint63, 37%uint63); (4%uint63, 41%uint63); (19%uint63, 21%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (31%uint63, 21%uint63); (4%uint63, 59%uint63); (4%uint63, 60%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (48%uint63, 4%uint63); (49%uint63, 5%uint63); (15%uint63, 7%uint63); (16%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (49%uint63, 12%uint63); (49%uint63, 13%uint63); (49%uint63, 14%uint63); (22%uint63, 17%uint63); (24%uint63, 18%uint63); (26%uint63, 20%uint63); (57%uint63, 23%uint63); (58%uint63, 28%uint63); (45%uint63, 6%uint63); (46%uint63, 6%uint63); (52%uint63, 37%uint63); (47%uint63, 6%uint63); (53%uint63, 39%uint63); (61%uint63, 29%uint63); (16%uint63, 38%uint63); (63%uint63, 30%uint63); (54%uint63, 41%uint63); (63%uint63, 31%uint63); (54%uint63, 41%uint63); (16%uint63, 40%uint63); (16%uint63, 42%uint63); (16%uint63, 43%uint63); (16%uint63, 44%uint63); (49%uint63, 19%uint63); (49%uint63, 21%uint63); (49%uint63, 25%uint63); (49%uint63, 27%uint63); (49%uint63, 27%uint63); (55%uint63, 6%uint63); (32%uint63, 6%uint63); (56%uint63, 6%uint63); (33%uint63, 6%uint63); (56%uint63, 6%uint63); (34%uint63, 6%uint63); (35%uint63, 6%uint63); (36%uint63, 6%uint63); (49%uint63, 60%uint63); (49%uint63, 62%uint63); (49%uint63, 62%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (16%uint63, 59%uint63); (16%uint63, 59%uint63); (63%uint63, 50%uint63); (63%uint63, 51%uint63); (63%uint63, 51%uint63); (49%uint63, 62%uint63); (49%uint63, 62%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (36%uint63, 6%uint63); (26%uint63, 20%uint63); (48%uint63, 4%uint63); (26%uint63, 20%uint63); (48%uint63, 4%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 10%uint63); (9%uint63, 21%uint63); (2%uint63, 12%uint63); (11%uint63, 21%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (16%uint63, 21%uint63); (2%uint63, 15%uint63); (18%uint63, 21%uint63); (2%uint63, 17%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 61%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (9%uint63, 21%uint63); (9%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (55%uint63, 3%uint63); (6%uint63, 21%uint63); (56%uint63, 5%uint63); (7%uint63, 21%uint63); (56%uint63, 8%uint63); (56%uint63, 10%uint63); (9%uint63, 21%uint63); (56%uint63, 12%uint63); (11%uint63, 21%uint63); (56%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (56%uint63, 16%uint63); (56%uint63, 18%uint63); (17%uint63, 21%uint63); (56%uint63, 20%uint63); (19%uint63, 21%uint63); (56%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 30%uint63); (56%uint63, 31%uint63); (56%uint63, 32%uint63); (56%uint63, 33%uint63); (56%uint63, 34%uint63); (56%uint63, 35%uint63); (56%uint63, 36%uint63); (56%uint63, 36%uint63); (56%uint63, 59%uint63); (56%uint63, 61%uint63); (56%uint63, 62%uint63); (56%uint63, 10%uint63); (56%uint63, 62%uint63); (56%uint63, 10%uint63); (56%uint63, 10%uint63); (56%uint63, 10%uint63); (56%uint63, 10%uint63); (56%uint63, 10%uint63); (55%uint63, 57%uint63); (55%uint63, 58%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (15%uint63, 21%uint63); (9%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (9%uint63, 21%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (17%uint63, 3%uint63); (39%uint63, 4%uint63); (39%uint63, 5%uint63); (39%uint63, 10%uint63); (33%uint63, 13%uint63); (34%uint63, 14%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (39%uint63, 29%uint63); (39%uint63, 15%uint63); (39%uint63, 16%uint63); (62%uint63, 11%uint63); (63%uint63, 12%uint63); (39%uint63, 24%uint63); (39%uint63, 25%uint63); (8%uint63, 26%uint63); (57%uint63, 20%uint63); (58%uint63, 21%uint63); (63%uint63, 22%uint63); (63%uint63, 23%uint63); (39%uint63, 27%uint63); (39%uint63, 28%uint63); (39%uint63, 31%uint63); (39%uint63, 32%uint63); (34%uint63, 60%uint63); (39%uint63, 35%uint63); (39%uint63, 36%uint63); (39%uint63, 29%uint63); (34%uint63, 61%uint63); (39%uint63, 29%uint63); (39%uint63, 29%uint63); (8%uint63, 18%uint63); (8%uint63, 19%uint63); (39%uint63, 44%uint63); (39%uint63, 45%uint63); (58%uint63, 40%uint63); (58%uint63, 41%uint63); (8%uint63, 30%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (39%uint63, 46%uint63); (39%uint63, 47%uint63); (39%uint63, 29%uint63); (39%uint63, 29%uint63); (39%uint63, 36%uint63); (39%uint63, 36%uint63); (58%uint63, 52%uint63); (58%uint63, 53%uint63); (39%uint63, 54%uint63); (39%uint63, 59%uint63); (63%uint63, 43%uint63); (63%uint63, 43%uint63); (39%uint63, 25%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (8%uint63, 37%uint63); (8%uint63, 38%uint63); (39%uint63, 25%uint63); (63%uint63, 50%uint63); (63%uint63, 51%uint63); (8%uint63, 26%uint63); (8%uint63, 26%uint63)].

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_013_00 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_1RE---_0RF0RD_1RA0LC_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_1LE---_0LF0LD_1LA0RC_0RB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_01 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_1RE---_0RF0RD_1RA0LC_0RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_1LE---_0LF0LD_1LA0RC_0LB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_02 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_1RE---_0RF0RD_1RA0LC_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_1LE---_0LF0LD_1LA0RC_1LB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_03 : ~halts (TM_from_str "1RB0LC_1LA1LC_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RC_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_04 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0RC_1RE0LD_1RF0RD_1RB1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB0LC_1LE0RD_1LF0LD_1LB1LG_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA1LG_0RA1RE_1RD1RF_0RE---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA1RG_0LA1LE_1LD1LF_0LE---_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_06 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA1LG_0RA1RE_1RD1RF_0RE---_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA1RG_0LA1LE_1LD1LF_0LE---_0LB0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_07 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0RE_1LE1RC_1RF0LC_1RC0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0LE_1RE1LC_1LF0RC_1LC0LG_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RD_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RG_1RE0LF_0RB0LF_1RG1LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0LG_1LE0RF_0LB0RF_1LG1RA_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD1LG_1RE---_0RF0RD_1RA0LC_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD1RG_1LE---_0LF0LD_1LA0RC_1LB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_11 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RG_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_12 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LD0LE_0LB1RE_0RA0RF_0RG---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LA_1RD0RE_0RB1LE_0LA0LF_0LG---_0LD0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_13 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LF_0RE---_0RA1RF_0LB0LG_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RF_0LE---_0LA1LF_0RB0RG_0RC0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_14 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_15 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LB0LD_1RE0RD_0RF---_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LB_0RB0RD_1LE0LD_0LF---_1LG1LE_0LA1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_16 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LB1LD_1RD0RE_1RF0RG_0RA1RE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LB_0RB1RD_1LD0LE_1LF0LG_0LA1LE_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_17 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LB1LD_1RD0RE_1RF1RG_0RA1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LB_0RB1RD_1LD0LE_1LF1LG_0LA1LE_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_18 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LB_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_19 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD1LE_1RB0LA_1RG1RF_---0LD_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD1RE_1LB0RA_1LG1LF_---0RD_0LD0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_20 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_21 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LE_1RA---_0RF1LF_0RA0RG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB0RE_1LA---_0LF1RF_0LA0LG_1LE0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_22 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LE_1RA---_0RF1LF_0RA0RG_1RE1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB0RE_1LA---_0LF1RF_0LA0LG_1LE1RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LF_0RE---_0RA1RA_1RG0LB_0LB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB1RF_0LE---_0LA1LA_1LG0RB_0RB1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_24 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LF_0RE---_0RA1RA_1RG0LB_0RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB1RF_0LE---_0LA1LA_1LG0RB_0LE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_25 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LF_0RE---_0RA1RA_1RG0LB_1LG1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB1RF_0LE---_0LA1LA_1LG0RB_1RG1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_26 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LC_0RE0RA_1LB1RF_---0RG_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD1RC_0LE0LA_1RB1LF_---0LG_1LC0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_27 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LF_0RE0RG_1RA1LA_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD1RF_0LE0LG_1LA1RA_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_28 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LF_0RE0RG_1RA1LA_1RE0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD1RF_0LE0LG_1LA1RA_1LE0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_29 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LE_1RA0RB_0LC0LF_0RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RE_1LA0LB_0RC0RF_0LD0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_30 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LE_1RA0RE_0LC0LF_0RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RE_1LA0LE_0RC0RF_0LD0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_31 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1LC---_1RA0LC_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1RC---_1LA0RC_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_32 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1LC---_1RA1LA_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1RC---_1LA1RA_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_33 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1LC---_1RA1LA_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1RC---_1LA1RA_1LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_34 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1RD---_1RA0LC_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1LD---_1LA0RC_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_35 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1RD---_1RA1LA_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1LD---_1LA1RA_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_36 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LG_0RF0RE_1RD---_1RA1LA_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RG_0LF0LE_1LD---_1LA1RA_1LF0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_37 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RE0LG_0RF0RE_0LA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LE0RG_0LF0LE_0RA0LD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_38 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_1RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_39 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_1LF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_40 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_0RE0RG_1RA0RF_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_0LE0LG_1LA0LF_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_41 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_0RE0RG_1RA1LA_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_0LE0LG_1LA1RA_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_42 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_0RE0RG_1RA1LA_1RE0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_0LE0LG_1LA1RA_1LE0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_43 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RF1RD_0RA1RE_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LF1LD_0LA1LE_0LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_44 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RF1RD_0RA1RE_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LF1LD_0LA1LE_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_45 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RG1LF_0RB0RB_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LG1RF_0LB0LB_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_46 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RG1LF_0RB0RE_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LG1RF_0LB0LE_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_47 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RG1LF_1RC0RB_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LG1RF_1LC0LB_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_48 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE---_1RG1LF_1RE0RB_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RG_0LE---_1LG1RF_1LE0LB_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_49 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LF_0RE0RG_1RA1LA_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RF_0LE0LG_1LA1RA_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_50 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LF_0RE0RG_1RA1LA_1RE0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RF_0LE0LG_1LA1RA_1LE0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_51 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LC_1RB0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RC_1LB0RE_1LF1RE_0LG1RD_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_52 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LF_0RE0RG_1RA1LA_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RF_0LE0LG_1LA1RA_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_53 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LF_0RE0RG_1RA1LA_1RE0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RF_0LE0LG_1LA1RA_1LE0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_54 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LG_0RE0RC_1RA0RF_0LB---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RG_0LE0LC_1LA0LF_0RB---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_55 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LG_0RE0RC_1RA0RF_0LB---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RG_0LE0LC_1LA0LF_0RB---_1LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_56 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_57 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LF_0RE0RG_1RA0RB_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RF_0LE0LG_1LA0LB_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_58 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_1LB0LB_0RG0RC_0LA0RF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1LF_1RB0RB_0LG0LC_0RA0LF_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_59 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LD_1LB1LC_1RF1LF_---0RG_0LA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RD_1RB1RC_1LF1RF_---0LG_0RA1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_60 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LF_0RE0RG_1RA0RB_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RF_0LE0LG_1LA0LB_0RC0RD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_61 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LG_0RE0RC_1RA0RF_1LA---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RG_0LE0LC_1LA0LF_1RA---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_62 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_63 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LG_1RE---_0RF0RD_1RA1LA_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RG_1LE---_0LF0LD_1LA1RA_0RC0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_64 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LG_1RE---_0RF0RD_1RA1LA_1RF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RG_1LE---_0LF0LD_1LA1RA_1LF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_65 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LE_1RA1LA_1LC1RG_0RC0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RE_1LA1RA_1RC1LG_0LC0LG_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_66 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LF_0RE1LF_1RA---_1LG0RD_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RF_0LE1RF_1LA---_1RG0LD_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_67 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LC_1LE0LB_0LB0RA_0LE1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RC_1RE0RB_0RB0LA_0RE1LG_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_68 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_0RE0RC_1RA1LA_0RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RG_0LE0LC_1LA1RA_0LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_69 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_0RE0RC_1RA1LA_0RE---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RG_0LE0LC_1LA1RA_0LE---_1LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_70 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_71 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LC_1RE0LB_1LD1RF_0RD---_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RC_1LE0RB_1RD1LF_0LD---_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_72 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LC_1RE0LB_1RB1RF_0RD---_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RC_1LE0RB_1LB1LF_0LD---_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_73 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LC_1RE0LB_1RG1RF_0RD---_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RC_1LE0RB_1LG1LF_0LD---_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_74 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LD_1RE1LA_0RG0RF_0RD---_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RD_1LE1RA_0LG0LF_0LD---_0LA0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_75 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0RD_1RC1RE_0RC1LF_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0LD_1LC1LE_0LC1RF_1RA0RF_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_76 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0RE_1LE0LB_1RF0RA_1RC0RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0LE_1RE0RB_1LF0LA_1LC0LE_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_77 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LG_1RE0LD_1RB1RF_0RB---_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RG_1LE0RD_1LB1LF_0LB---_0RA0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_78 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RE_1RC0LF_0LE0RD_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1LE_1LC0RF_0RE0LD_1RA0RF_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_79 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_80 : ~halts (TM_from_str "1RB0LC_1LB0LC_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RB0RC_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_81 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD0LE_1LC0RC_1LA0RF_1RG---_0RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD0RE_1RC0LC_1RA0LF_1LG---_0LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_82 : ~halts (TM_from_str "1RB0LC_1LB0RC_1RE1LD_0LC0LE_0RF0RC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RB0LC_1LE1RD_0RC0RE_0LF0LC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_83 : ~halts (TM_from_str "1RB0LC_1LB1RA_1LF1RD_0RE---_0RF1RF_1RC0LG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RB1LA_1RF1LD_0LE---_0LF1LF_1LC0RG_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_84 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RG1LD_0LA1RE_0RF0LF_0RB1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RB1LC_1LG1RD_0RA1LE_0LF0RF_0LB1LD_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_013_85 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RE1LD_1LB1RB_1RF0RE_0RG---_1RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RA_1LE1RD_1RB1LB_1LF0LE_0LG---_1LD1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_86 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LD0RD_1RE1LB_1LA0RF_1RG0RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RD_1RD0LD_1LE1RB_1RA0LF_1LG0LC_---0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_87 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LA0RD_0LB1RE_1RC0RF_0RA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RF_1RA0LD_0RB1LE_1LC0LF_0LA1LG_0LE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_88 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LA0RD_0LB1RE_1RC0RG_0RE1RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RF_1RA0LD_0RB1LE_1LC0LG_0LE1LF_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_89 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LD0LB_1RE1RF_0RA1RG_1LA---_1RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RG_0RD0RB_1LE1LF_0LA1LG_1RA---_1LB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_90 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD1LB_1RF0RE_---1RF_1RE0RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD1RB_1LF0LE_---1LF_1LE0LG_1RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_91 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LB_1RE0LA_0RF0RD_1LA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RB_1LE0RA_0LF0LD_1RA1LG_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_92 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LB_1RE0LA_0RF1RD_1LC1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RB_1LE0RA_0LF1LD_1RC1LG_0RE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_93 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LB_1RE0LA_0RF1RD_1LC1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RB_1LE0RA_0LF1LD_1RC1LG_1LE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_94 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LB_1RE0LA_1RF0RD_0RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RB_1LE0RA_1LF0LD_0LA0LG_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_95 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_1LA0RF_0LA0LF_1RG---_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_1RA0LF_0RA0RF_1LG---_0LC0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_96 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_1LA0RF_0LA1RC_1RG---_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_1RA0LF_0RA1LC_1LG---_0LC0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_013_97 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RE0LD_1LA0RF_1LC0RC_1RG---_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LA_1LE0RD_1RA0LF_1RC0LC_1LG---_0LC0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_013_98 : ~halts (TM_from_str "1RB0LC_1LC0RD_---0LD_1RE1LF_1RF0RE_1RG1RA_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_---0RD_1LE1RF_1LF0LE_1LG1LA_0RG0LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_013_99 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RA0RE_1RG0RF_1RG0LA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LA0LE_1LG0LF_1LG0RA_---1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
