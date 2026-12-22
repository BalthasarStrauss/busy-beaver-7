(* FAR7_043.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 43/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (14%uint63, 4%uint63); (19%uint63, 6%uint63); (51%uint63, 9%uint63); (26%uint63, 10%uint63); (52%uint63, 12%uint63); (54%uint63, 13%uint63); (7%uint63, 11%uint63); (31%uint63, 15%uint63); (35%uint63, 23%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (54%uint63, 18%uint63); (50%uint63, 22%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (7%uint63, 21%uint63); (54%uint63, 20%uint63); (7%uint63, 25%uint63); (53%uint63, 37%uint63); (50%uint63, 30%uint63); (14%uint63, 24%uint63); (19%uint63, 34%uint63); (53%uint63, 42%uint63); (54%uint63, 27%uint63); (7%uint63, 36%uint63); (14%uint63, 32%uint63); (14%uint63, 33%uint63); (50%uint63, 41%uint63); (54%uint63, 38%uint63); (19%uint63, 46%uint63); (19%uint63, 47%uint63); (26%uint63, 40%uint63); (54%uint63, 62%uint63); (53%uint63, 42%uint63); (14%uint63, 39%uint63); (7%uint63, 48%uint63); (19%uint63, 60%uint63); (31%uint63, 49%uint63); (50%uint63, 41%uint63); (14%uint63, 45%uint63); (54%uint63, 62%uint63); (54%uint63, 62%uint63); (19%uint63, 60%uint63); (26%uint63, 57%uint63); (26%uint63, 58%uint63); (53%uint63, 42%uint63); (50%uint63, 22%uint63); (54%uint63, 59%uint63); (51%uint63, 55%uint63); (51%uint63, 56%uint63); (54%uint63, 62%uint63); (51%uint63, 61%uint63); (7%uint63, 11%uint63); (7%uint63, 11%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (7%uint63, 48%uint63); (26%uint63, 58%uint63); (7%uint63, 11%uint63); (7%uint63, 17%uint63); (7%uint63, 11%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (14%uint63, 4%uint63); (17%uint63, 6%uint63); (59%uint63, 10%uint63); (25%uint63, 9%uint63); (60%uint63, 11%uint63); (60%uint63, 12%uint63); (31%uint63, 15%uint63); (7%uint63, 13%uint63); (7%uint63, 16%uint63); (7%uint63, 18%uint63); (38%uint63, 23%uint63); (60%uint63, 19%uint63); (43%uint63, 20%uint63); (48%uint63, 28%uint63); (60%uint63, 21%uint63); (49%uint63, 29%uint63); (7%uint63, 22%uint63); (43%uint63, 27%uint63); (7%uint63, 26%uint63); (62%uint63, 35%uint63); (14%uint63, 24%uint63); (52%uint63, 34%uint63); (60%uint63, 30%uint63); (62%uint63, 41%uint63); (43%uint63, 40%uint63); (14%uint63, 32%uint63); (14%uint63, 33%uint63); (7%uint63, 36%uint63); (60%uint63, 37%uint63); (52%uint63, 44%uint63); (52%uint63, 45%uint63); (25%uint63, 39%uint63); (14%uint63, 42%uint63); (62%uint63, 53%uint63); (7%uint63, 46%uint63); (60%uint63, 55%uint63); (31%uint63, 58%uint63); (43%uint63, 40%uint63); (14%uint63, 47%uint63); (52%uint63, 63%uint63); (60%uint63, 54%uint63); (25%uint63, 50%uint63); (25%uint63, 51%uint63); (62%uint63, 53%uint63); (52%uint63, 63%uint63); (60%uint63, 55%uint63); (60%uint63, 55%uint63); (31%uint63, 58%uint63); (31%uint63, 58%uint63); (60%uint63, 21%uint63); (14%uint63, 47%uint63); (7%uint63, 46%uint63); (7%uint63, 18%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (43%uint63, 20%uint63); (59%uint63, 56%uint63); (59%uint63, 57%uint63); (7%uint63, 13%uint63); (60%uint63, 55%uint63); (25%uint63, 51%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (5%uint63, 3%uint63); (40%uint63, 9%uint63); (8%uint63, 39%uint63); (41%uint63, 10%uint63); (7%uint63, 43%uint63); (14%uint63, 42%uint63); (53%uint63, 16%uint63); (11%uint63, 45%uint63); (51%uint63, 12%uint63); (18%uint63, 44%uint63); (13%uint63, 48%uint63); (19%uint63, 46%uint63); (53%uint63, 22%uint63); (17%uint63, 54%uint63); (51%uint63, 15%uint63); (27%uint63, 50%uint63); (53%uint63, 25%uint63); (53%uint63, 29%uint63); (21%uint63, 59%uint63); (33%uint63, 52%uint63); (51%uint63, 20%uint63); (24%uint63, 61%uint63); (35%uint63, 55%uint63); (51%uint63, 23%uint63); (28%uint63, 62%uint63); (53%uint63, 32%uint63); (36%uint63, 56%uint63); (51%uint63, 26%uint63); (31%uint63, 62%uint63); (36%uint63, 56%uint63); (51%uint63, 30%uint63); (53%uint63, 37%uint63); (31%uint63, 62%uint63); (53%uint63, 38%uint63); (53%uint63, 38%uint63); (51%uint63, 34%uint63); (51%uint63, 34%uint63); (60%uint63, 9%uint63); (8%uint63, 47%uint63); (41%uint63, 49%uint63); (60%uint63, 9%uint63); (7%uint63, 43%uint63); (60%uint63, 9%uint63); (7%uint63, 43%uint63); (60%uint63, 9%uint63); (60%uint63, 9%uint63); (7%uint63, 43%uint63); (51%uint63, 63%uint63); (60%uint63, 9%uint63); (8%uint63, 58%uint63); (60%uint63, 9%uint63); (41%uint63, 49%uint63); (7%uint63, 43%uint63); (60%uint63, 9%uint63); (60%uint63, 9%uint63); (53%uint63, 29%uint63); (60%uint63, 9%uint63); (7%uint63, 43%uint63); (8%uint63, 47%uint63); (7%uint63, 43%uint63); (7%uint63, 43%uint63); (13%uint63, 48%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 5%uint63); (14%uint63, 4%uint63); (15%uint63, 6%uint63); (8%uint63, 10%uint63); (7%uint63, 25%uint63); (16%uint63, 11%uint63); (47%uint63, 9%uint63); (26%uint63, 54%uint63); (20%uint63, 19%uint63); (12%uint63, 30%uint63); (13%uint63, 31%uint63); (47%uint63, 17%uint63); (47%uint63, 18%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (27%uint63, 54%uint63); (28%uint63, 32%uint63); (29%uint63, 33%uint63); (21%uint63, 48%uint63); (35%uint63, 54%uint63); (47%uint63, 24%uint63); (36%uint63, 10%uint63); (37%uint63, 10%uint63); (40%uint63, 50%uint63); (34%uint63, 25%uint63); (14%uint63, 58%uint63); (14%uint63, 58%uint63); (59%uint63, 54%uint63); (62%uint63, 54%uint63); (38%uint63, 25%uint63); (39%uint63, 25%uint63); (41%uint63, 48%uint63); (42%uint63, 48%uint63); (47%uint63, 49%uint63); (14%uint63, 58%uint63); (26%uint63, 54%uint63); (26%uint63, 54%uint63); (47%uint63, 56%uint63); (47%uint63, 57%uint63); (62%uint63, 54%uint63); (47%uint63, 44%uint63); (47%uint63, 45%uint63); (37%uint63, 10%uint63); (40%uint63, 50%uint63); (40%uint63, 50%uint63); (47%uint63, 24%uint63); (14%uint63, 43%uint63); (55%uint63, 25%uint63); (20%uint63, 51%uint63); (42%uint63, 48%uint63); (46%uint63, 48%uint63); (47%uint63, 24%uint63); (47%uint63, 24%uint63); (16%uint63, 11%uint63); (47%uint63, 57%uint63); (20%uint63, 60%uint63); (20%uint63, 61%uint63); (37%uint63, 10%uint63); (14%uint63, 58%uint63); (52%uint63, 48%uint63); (53%uint63, 48%uint63); (14%uint63, 58%uint63); (37%uint63, 10%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (44%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (52%uint63, 27%uint63); (54%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (36%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 51%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 39%uint63); (42%uint63, 21%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (2%uint63, 30%uint63); (2%uint63, 60%uint63); (2%uint63, 31%uint63); (2%uint63, 61%uint63); (35%uint63, 21%uint63); (2%uint63, 62%uint63); (35%uint63, 21%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (44%uint63, 25%uint63); (46%uint63, 26%uint63); (47%uint63, 27%uint63); (48%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (2%uint63, 31%uint63); (53%uint63, 21%uint63); (2%uint63, 33%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 54%uint63); (2%uint63, 61%uint63); (2%uint63, 55%uint63); (2%uint63, 62%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (30%uint63, 21%uint63); (2%uint63, 38%uint63); (32%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 38%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (49%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (49%uint63, 22%uint63); (58%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (19%uint63, 21%uint63); (2%uint63, 37%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 43%uint63); (2%uint63, 38%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 21%uint63); (8%uint63, 42%uint63); (3%uint63, 2%uint63); (9%uint63, 44%uint63); (10%uint63, 46%uint63); (11%uint63, 47%uint63); (3%uint63, 4%uint63); (3%uint63, 5%uint63); (3%uint63, 6%uint63); (3%uint63, 12%uint63); (3%uint63, 13%uint63); (14%uint63, 48%uint63); (15%uint63, 49%uint63); (3%uint63, 16%uint63); (3%uint63, 17%uint63); (19%uint63, 50%uint63); (20%uint63, 51%uint63); (20%uint63, 51%uint63); (3%uint63, 18%uint63); (3%uint63, 18%uint63); (52%uint63, 22%uint63); (54%uint63, 23%uint63); (56%uint63, 24%uint63); (58%uint63, 25%uint63); (59%uint63, 26%uint63); (60%uint63, 27%uint63); (61%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (37%uint63, 47%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (41%uint63, 47%uint63); (43%uint63, 47%uint63); (45%uint63, 47%uint63); (45%uint63, 47%uint63); (3%uint63, 38%uint63); (31%uint63, 49%uint63); (32%uint63, 49%uint63); (32%uint63, 49%uint63); (3%uint63, 39%uint63); (52%uint63, 22%uint63); (3%uint63, 40%uint63); (52%uint63, 22%uint63); (3%uint63, 40%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (3%uint63, 4%uint63); (3%uint63, 30%uint63); (3%uint63, 4%uint63); (3%uint63, 33%uint63); (3%uint63, 4%uint63); (3%uint63, 34%uint63); (3%uint63, 4%uint63); (3%uint63, 4%uint63); (3%uint63, 4%uint63); (3%uint63, 4%uint63); (3%uint63, 4%uint63); (20%uint63, 51%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (21%uint63, 30%uint63); (22%uint63, 43%uint63); (23%uint63, 44%uint63); (24%uint63, 51%uint63); (25%uint63, 56%uint63); (26%uint63, 56%uint63); (27%uint63, 56%uint63); (28%uint63, 56%uint63); (29%uint63, 56%uint63); (29%uint63, 56%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (12%uint63, 40%uint63); (35%uint63, 59%uint63); (36%uint63, 60%uint63); (37%uint63, 61%uint63); (39%uint63, 63%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (21%uint63, 30%uint63); (39%uint63, 63%uint63); (21%uint63, 30%uint63); (13%uint63, 50%uint63); (13%uint63, 52%uint63); (13%uint63, 53%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (31%uint63, 5%uint63); (32%uint63, 5%uint63); (33%uint63, 5%uint63); (34%uint63, 5%uint63); (13%uint63, 58%uint63); (14%uint63, 45%uint63); (12%uint63, 49%uint63); (14%uint63, 46%uint63); (14%uint63, 47%uint63); (38%uint63, 5%uint63); (13%uint63, 62%uint63); (12%uint63, 55%uint63); (38%uint63, 5%uint63); (14%uint63, 48%uint63); (12%uint63, 55%uint63); (12%uint63, 55%uint63); (12%uint63, 55%uint63); (14%uint63, 54%uint63); (12%uint63, 55%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 55%uint63); (11%uint63, 56%uint63); (11%uint63, 57%uint63); (11%uint63, 58%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (20%uint63, 10%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 46%uint63); (16%uint63, 49%uint63); (13%uint63, 47%uint63); (16%uint63, 50%uint63); (16%uint63, 51%uint63); (16%uint63, 52%uint63); (16%uint63, 52%uint63); (13%uint63, 53%uint63); (13%uint63, 54%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (18%uint63, 60%uint63); (15%uint63, 26%uint63); (15%uint63, 28%uint63); (15%uint63, 29%uint63); (15%uint63, 30%uint63); (15%uint63, 31%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (15%uint63, 31%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (13%uint63, 54%uint63); (17%uint63, 34%uint63); (17%uint63, 35%uint63); (17%uint63, 36%uint63); (17%uint63, 36%uint63); (14%uint63, 45%uint63); (14%uint63, 45%uint63); (12%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (19%uint63, 21%uint63); (19%uint63, 21%uint63); (12%uint63, 27%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (14%uint63, 4%uint63); (19%uint63, 6%uint63); (49%uint63, 9%uint63); (26%uint63, 10%uint63); (50%uint63, 12%uint63); (52%uint63, 13%uint63); (7%uint63, 11%uint63); (34%uint63, 15%uint63); (35%uint63, 23%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (52%uint63, 18%uint63); (51%uint63, 22%uint63); (45%uint63, 27%uint63); (46%uint63, 28%uint63); (7%uint63, 21%uint63); (52%uint63, 20%uint63); (7%uint63, 25%uint63); (55%uint63, 36%uint63); (51%uint63, 30%uint63); (14%uint63, 24%uint63); (62%uint63, 32%uint63); (55%uint63, 39%uint63); (52%uint63, 29%uint63); (14%uint63, 31%uint63); (14%uint63, 33%uint63); (7%uint63, 37%uint63); (51%uint63, 42%uint63); (62%uint63, 43%uint63); (26%uint63, 40%uint63); (62%uint63, 44%uint63); (52%uint63, 38%uint63); (52%uint63, 13%uint63); (14%uint63, 41%uint63); (55%uint63, 61%uint63); (7%uint63, 47%uint63); (14%uint63, 48%uint63); (34%uint63, 56%uint63); (62%uint63, 63%uint63); (51%uint63, 42%uint63); (26%uint63, 59%uint63); (26%uint63, 60%uint63); (52%uint63, 13%uint63); (52%uint63, 13%uint63); (55%uint63, 61%uint63); (62%uint63, 63%uint63); (49%uint63, 53%uint63); (49%uint63, 54%uint63); (52%uint63, 38%uint63); (49%uint63, 57%uint63); (7%uint63, 11%uint63); (7%uint63, 11%uint63); (52%uint63, 13%uint63); (51%uint63, 22%uint63); (7%uint63, 11%uint63); (7%uint63, 11%uint63); (34%uint63, 56%uint63); (34%uint63, 56%uint63); (14%uint63, 48%uint63); (52%uint63, 20%uint63); (26%uint63, 60%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (16%uint63, 3%uint63); (12%uint63, 7%uint63); (21%uint63, 5%uint63); (20%uint63, 11%uint63); (8%uint63, 6%uint63); (9%uint63, 6%uint63); (38%uint63, 10%uint63); (48%uint63, 13%uint63); (33%uint63, 26%uint63); (15%uint63, 6%uint63); (21%uint63, 14%uint63); (39%uint63, 32%uint63); (20%uint63, 22%uint63); (49%uint63, 19%uint63); (16%uint63, 17%uint63); (60%uint63, 25%uint63); (20%uint63, 28%uint63); (47%uint63, 32%uint63); (21%uint63, 18%uint63); (16%uint63, 23%uint63); (24%uint63, 6%uint63); (60%uint63, 25%uint63); (52%uint63, 54%uint63); (9%uint63, 6%uint63); (35%uint63, 6%uint63); (20%uint63, 28%uint63); (29%uint63, 6%uint63); (55%uint63, 58%uint63); (20%uint63, 28%uint63); (20%uint63, 28%uint63); (50%uint63, 6%uint63); (21%uint63, 27%uint63); (20%uint63, 28%uint63); (49%uint63, 56%uint63); (20%uint63, 28%uint63); (61%uint63, 58%uint63); (16%uint63, 23%uint63); (21%uint63, 30%uint63); (60%uint63, 25%uint63); (60%uint63, 25%uint63); (60%uint63, 25%uint63); (60%uint63, 25%uint63); (60%uint63, 25%uint63); (63%uint63, 58%uint63); (60%uint63, 25%uint63); (21%uint63, 31%uint63); (16%uint63, 23%uint63); (16%uint63, 23%uint63); (49%uint63, 56%uint63); (60%uint63, 25%uint63); (16%uint63, 23%uint63); (63%uint63, 58%uint63); (59%uint63, 32%uint63); (16%uint63, 23%uint63); (47%uint63, 32%uint63); (20%uint63, 28%uint63); (59%uint63, 32%uint63); (21%uint63, 34%uint63); (21%uint63, 14%uint63); (16%uint63, 23%uint63); (20%uint63, 28%uint63); (16%uint63, 23%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_1RE0LD_1RF1RD_0RC1LC_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1RD_1LE0RD_1LF1LD_0LC1RC_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_1RE0LD_1RF1RD_0RC1LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1RD_1LE0RD_1LF1LD_0LC1RC_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1RF_1LC0LB_1RE---_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LC0RD_1RE1LF_1RC0RB_1LE---_1LB0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_1RE0LG_---0RF_1LG1RA_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_1LE0RG_---0LF_1RG1LA_0RA0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_04 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LA_0RA0RE_1RG1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RA_0LA0LE_1LG1LE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LA_0RA1LA_1RG1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RA_0LA1RA_1LG1LE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_06 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LA_0RA1LE_1RG1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RA_0LA1RE_1LG1LE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LA_0RA1RE_1RG1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RA_0LA1LE_1LG1LE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_08 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0LC_0RE0LB_---1LF_1RA0RG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0RC_0LE0RB_---1RF_1LA0LG_1LA0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_09 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0LC_1RE0LB_---0RF_1RA0RG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0RC_1LE0RB_---0LF_1LA0LG_1LA0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_10 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RE1LA_1RG1LE_0LF0RA_0LD0LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RD_0LE1RA_1LG1RE_0RF0LA_0RD0RC_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_11 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE1LD_0LC0LA_1RF0LB_0RG1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE1RD_0RC0RA_1LF0RB_0LG1LA_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1LE0LB_1RE0RA_0RG0RD_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1RE0RB_1LE0LA_0LG0LD_---1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1LE0LB_1RE0RA_1RG0RD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1RE0RB_1LE0LA_1LG0LD_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1LE0LB_1RE0RA_1RG0RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1RE0RB_1LE0LA_1LG0LD_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_15 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_1LE0LB_1RE0RA_1RG0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_1RE0RB_1LE0LA_1LG0LD_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_16 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---0RA_1LB0LA_1RA1RG_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LD0RB_---0LA_1RB0RA_1LA1LG_1LD1RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---1RA_1LF0LF_1LG0RC_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LD0RB_---1LA_1RF0RF_1RG0LC_0RA1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_18 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---1RA_1LG0LF_1LG0RC_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RE_1LD0RB_---1LA_1RG0RF_1RG0LC_0RA1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_19 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LA0RD_1RE1RD_0LB1RC_1RG1LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RA0LD_1LE1LD_0RB1LC_1LG1RB_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_20 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA0RD_1RC1LE_0LD0LC_0LD0RG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA0LD_1LC1RE_0RD0RC_0RD0LG_---0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_21 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA0RD_1RC1LE_0RB0LC_0LD0RG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA0LD_1LC1RE_0LB0RC_0RD0LG_---0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_22 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA1RD_0LB1LE_1LC1LD_0RG0LE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA1LD_0RB1RE_1RC1RD_0LG0RE_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_23 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RD0LB_0RA1RE_0RC---_0LC0RG_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LD0RB_0LA1LE_0LC---_0RC0LG_1LC1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_24 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_---0RE_1RA1LB_0RB0RC_1LB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1RG_1LD0RB_---0LE_1LA1RB_0LB0LC_1RB0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_25 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LE---_------") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RE---_------") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_26 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LF1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RF1LG_0RD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_27 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LG---_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RG---_0RD---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_28 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LG---_0LG1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RG---_0RG1RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_29 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LG---_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RG---_0RG1LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_30 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_1LG---_0RG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_1RG---_0LG0RE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_043_31 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_1RF1LG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_1LF1RG_---0RE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_32 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD1RF_0LE1LG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0LD_1LC1RE_0RD1LF_0RE1RG_---0RC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_33 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_0LE1LD_1RA0LA_0RD1RC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LG0RD_0RE1RD_1LA0RA_0LD1LC_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_34 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0RD_1RC1LE_0LD0LC_0LE1RG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0LD_1LC1RE_0RD0RC_0RE1LG_---0LB") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_35 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG1LD_1RE0LG_---1LF_0RG0RD_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG1RD_1LE0RG_---1RF_0LG0LD_1RA1RC") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_36 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LD0LC_1LE0LG_1RA0LB_0RA---_0LD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RD0RC_1RE0RG_1LA0RB_0LA---_0RD0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_37 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LD0LC_1LE1LG_1RA0LB_0RA---_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RD0RC_1RE1RG_1LA0RB_0LA---_0LC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_38 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD0RC_1LE0LB_1LF0RG_1RE0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD0LC_1RE0RB_1RF0LG_1LE0RD_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_39 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LE0LD_1LC1LC_1LF0LA_1RG1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RE0RD_1RC1RC_1RF0RA_1LG1RE_---0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_40 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LE0LD_1RD1LC_1LF0LA_1RG1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RE0RD_1LD1RC_1RF0RA_1LG1RE_---0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_41 : ~halts (TM_from_str "1RB0RF_1LC1RD_---1LD_1RE0LG_0RB0RF_1LG1RA_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_---1RD_1LE0RG_0LB0LF_1RG1LA_0RA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_42 : ~halts (TM_from_str "1RB0RF_1LC1RD_---1LD_1RE0LG_0RC0RF_1LG1RA_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_---1RD_1LE0RG_0LC0LF_1RG1LA_0RA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_43 : ~halts (TM_from_str "1RB0RF_1LC1RD_---1LD_1RE0LG_1RC0RF_1LG1RA_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_---1RD_1LE0RG_1LC0LF_1RG1LA_0RA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_44 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0LC_1LE0RG_1LF0RF_1RA0RE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD0RC_1RE0LG_1RF0LF_1LA0LE_0RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_45 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0LC_1LE1RG_1LF0RF_1RA0RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD0RC_1RE1LG_1RF0LF_1LA0LE_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_46 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RB0LD_0RE1LG_1RA0LG_0RC---_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LB0RD_0LE1RG_1LA0RG_0LC---_0RC0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_47 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_1RE0RG_1LF0LA_1RD0LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_1LE0LG_1RF0RA_1LD0RE_1LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_48 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RE1LA_1RG0RC_1LF0RA_0LA0LE_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LD_1LE1RA_1LG0LC_1RF0LA_0RA0RE_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_49 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1LA1LG_1RA---_1RA0LC_0LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1RA1RG_1LA---_1LA0RC_0RC0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_50 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1LA1LG_1RA---_1RA0LC_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1RA1RG_1LA---_1LA0RC_0RC0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_51 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1LA1LG_1RA---_1RA0LC_1RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1RA1RG_1LA---_1LA0RC_1LD0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_52 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA1LD_0LC0LB_0LA0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RA1RD_0RC0RB_0RA0LF_0LG1LB_---1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_53 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA1LD_0LC0LB_0LE0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RA1RD_0RC0RB_0RE0LF_0LG1LB_---1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_54 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA1RD_0RB0RC_0LA0LG_1RG---_1LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RA1LD_0LB0LC_0RA0RG_1LG---_1RE1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_55 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LB_0RE0LA_1LC1LF_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RB_0LE0RA_1RC1RF_1LG0RD_---0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_56 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA1LC_0RB1RC_---0RG_0RC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA1RC_0LB1LC_---0LG_0LC1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_57 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA1LE_0LC0LA_0RG---_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA1RE_0RC0RA_0LG---_0RD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_58 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LF1LD_0RE0LC_0RG0RD_1RA1LB_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RF1RD_0LE0RC_0LG0LD_1LA1RB_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_59 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LF1LD_0RE0LC_1LG0RD_1RA1LB_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RF1RD_0LE0RC_1RG0LD_1LA1RB_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_60 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RE0LD_0LE0LC_1LA1RB_0RB1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LE0RD_0RE0RC_1RA1LB_0LB1LG_0LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_61 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE0LC_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE0RC_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_62 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE0LC_1RA0LG_0RA---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE0RC_1LA0RG_0LA---_0RA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_63 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE0RC_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE0LC_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_64 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE0RD_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE0LD_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_65 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE0RG_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE0LG_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_66 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1LC_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1RC_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_67 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1LC_1RA0LG_0RA---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1RC_1LA0RG_0LA---_0RA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_68 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1LE_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1RE_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_69 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1RB_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1LB_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_70 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1RD_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1LD_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_71 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE1RF_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1RE1LF_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_72 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RC1LE_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LC1RE_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_73 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0RD_1LE1LB_1RA0RA_1RA0LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0LD_1RE1RB_1LA0LA_1LA0RD_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_74 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0RD_1LE1LB_1RA0RE_1RA0LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0LD_1RE1RB_1LA0LE_1LA0RD_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_75 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LC_1LE1LB_1RA0RA_1RA0LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RC_1RE1RB_1LA0LA_1LA0RD_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_76 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LC_1LE1LB_1RA0RE_1RA0LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RC_1RE1RB_1LA0LE_1LA0RD_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_77 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LA1LD_0LE0LC_1RF1RA_1LF1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RA1RD_0RE0RC_1LF1LA_1RF1LE_0RD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_78 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1RE0LA_---0RA_1RE1LC_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RB_1LE0RA_---0LA_1LE1RC_1RD0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_79 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0RE0LG_---1LF_1RA1RD_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_0LE0RG_---1RF_1LA1LD_1RB0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_80 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_1RE0LG_---0RF_1RA1RD_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_1LE0RG_---0LF_1LA1LD_1RB0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_81 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LD_1LE0RA_1LF1RA_0RB0LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RD_1RE0LA_1RF1LA_0LB0RC_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_82 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1LB_1RE0LE_1LC0RA_1RC0RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1RB_1LE0RE_1RC0LA_1LC0LD_---1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_83 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC0LD_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC0RD_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_84 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC0LD_1RA0LG_0RA---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC0RD_1LA0RG_0LA---_0RA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_85 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC1LE_1RF0LC_1RA0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC1RE_1LF0RC_1LA0LE_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_86 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC1RD_1RA0LG_0RA---_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC1LD_1LA0RG_0LA---_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_87 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC1RD_1RA0LG_0RA---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC1LD_1LA0RG_0LA---_0RA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_88 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_1RE0LD_1RF1RD_0RC1LC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_1LE0RD_1LF1LD_0LC1RC_---0RA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_89 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RB_1RE0LA_1RF0LF_1LD1LG_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LB_1LE0RA_1LF0RF_1RD1RG_0RA0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_043_90 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LE_1RE1RF_0LD0RD_1LG0LG_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0RE_1LE1LF_0RD0LD_1RG0RG_1LA0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_043_91 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LD_1RE0RA_1LF0LE_1RD1RG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD0RD_1LE0LA_1RF0RE_1LD1LG_---1RE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_92 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD0LA_1RE---_1LF1RF_1RB1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD0RA_1LE---_1RF1LF_1LB1RG_0RF0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_043_93 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD0RA_0LE1LB_1LD0RG_1RD---_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD0LA_0RE1RB_1RD0LG_1LD---_0LE1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_94 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1RA_1LE0LD_1LF---_0LG0RC_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RC_0LD1LA_1RE0RD_1RF---_0RG0LC_1RB0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_95 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LC0LD_1RF0LE_0LD0LA_0RG---_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RC_1RC0RD_1LF0RE_0RD0RA_0LG---_1LC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_96 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_0LE0LB_1RA0LF_0RA0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LE_0RE0RB_1LA0RF_0LA0LG_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_97 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_0LE0LB_1RA0LF_0RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LE_0RE0RB_1LA0RF_0LA1LG_0RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_98 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RF_0LE0RD_1LB0LC_1RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LF_0RE0LD_1RB0RC_1LA0LG_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_043_99 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RG_1RG1LE_1RA0LG_0LC---_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LG_1LG1RE_1LA0RG_0RC---_0LA0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
