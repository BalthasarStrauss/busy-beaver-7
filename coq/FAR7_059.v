(* FAR7_059.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 59/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (12%uint63, 8%uint63); (5%uint63, 14%uint63); (24%uint63, 10%uint63); (27%uint63, 11%uint63); (13%uint63, 35%uint63); (15%uint63, 37%uint63); (4%uint63, 6%uint63); (16%uint63, 38%uint63); (4%uint63, 7%uint63); (4%uint63, 9%uint63); (44%uint63, 8%uint63); (27%uint63, 19%uint63); (17%uint63, 33%uint63); (27%uint63, 21%uint63); (27%uint63, 23%uint63); (29%uint63, 31%uint63); (45%uint63, 62%uint63); (4%uint63, 18%uint63); (47%uint63, 62%uint63); (4%uint63, 20%uint63); (49%uint63, 62%uint63); (4%uint63, 22%uint63); (46%uint63, 8%uint63); (26%uint63, 38%uint63); (27%uint63, 32%uint63); (53%uint63, 8%uint63); (39%uint63, 40%uint63); (54%uint63, 8%uint63); (55%uint63, 62%uint63); (4%uint63, 25%uint63); (4%uint63, 30%uint63); (28%uint63, 48%uint63); (36%uint63, 38%uint63); (51%uint63, 33%uint63); (27%uint63, 41%uint63); (56%uint63, 33%uint63); (60%uint63, 33%uint63); (54%uint63, 8%uint63); (4%uint63, 34%uint63); (4%uint63, 43%uint63); (57%uint63, 58%uint63); (55%uint63, 62%uint63); (44%uint63, 8%uint63); (27%uint63, 23%uint63); (44%uint63, 8%uint63); (27%uint63, 23%uint63); (42%uint63, 48%uint63); (27%uint63, 23%uint63); (52%uint63, 38%uint63); (29%uint63, 31%uint63); (27%uint63, 59%uint63); (44%uint63, 8%uint63); (44%uint63, 8%uint63); (27%uint63, 23%uint63); (29%uint63, 31%uint63); (54%uint63, 8%uint63); (4%uint63, 50%uint63); (4%uint63, 43%uint63); (29%uint63, 31%uint63); (29%uint63, 31%uint63); (60%uint63, 33%uint63); (29%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (14%uint63, 4%uint63); (3%uint63, 28%uint63); (15%uint63, 6%uint63); (5%uint63, 29%uint63); (63%uint63, 7%uint63); (17%uint63, 38%uint63); (21%uint63, 39%uint63); (26%uint63, 40%uint63); (27%uint63, 41%uint63); (53%uint63, 59%uint63); (54%uint63, 60%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (62%uint63, 16%uint63); (62%uint63, 20%uint63); (18%uint63, 29%uint63); (63%uint63, 7%uint63); (63%uint63, 8%uint63); (63%uint63, 9%uint63); (19%uint63, 29%uint63); (63%uint63, 7%uint63); (24%uint63, 6%uint63); (25%uint63, 6%uint63); (62%uint63, 42%uint63); (62%uint63, 43%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (22%uint63, 28%uint63); (23%uint63, 28%uint63); (62%uint63, 44%uint63); (62%uint63, 45%uint63); (62%uint63, 46%uint63); (62%uint63, 47%uint63); (30%uint63, 6%uint63); (31%uint63, 6%uint63); (32%uint63, 6%uint63); (33%uint63, 6%uint63); (34%uint63, 28%uint63); (35%uint63, 28%uint63); (36%uint63, 28%uint63); (37%uint63, 28%uint63); (48%uint63, 29%uint63); (49%uint63, 29%uint63); (50%uint63, 29%uint63); (51%uint63, 29%uint63); (52%uint63, 29%uint63); (52%uint63, 29%uint63); (63%uint63, 10%uint63); (63%uint63, 11%uint63); (63%uint63, 12%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (62%uint63, 47%uint63); (56%uint63, 6%uint63); (56%uint63, 6%uint63); (57%uint63, 28%uint63); (58%uint63, 28%uint63); (58%uint63, 28%uint63); (62%uint63, 16%uint63); (62%uint63, 20%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (52%uint63, 27%uint63); (55%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 53%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 53%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 38%uint63); (2%uint63, 33%uint63); (2%uint63, 39%uint63); (2%uint63, 34%uint63); (2%uint63, 40%uint63); (2%uint63, 35%uint63); (19%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (37%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 59%uint63); (41%uint63, 21%uint63); (2%uint63, 60%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (40%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (47%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 34%uint63); (19%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (17%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (53%uint63, 21%uint63); (40%uint63, 61%uint63); (41%uint63, 24%uint63); (40%uint63, 63%uint63); (41%uint63, 24%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (2%uint63, 7%uint63); (10%uint63, 21%uint63); (2%uint63, 9%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (46%uint63, 22%uint63); (49%uint63, 23%uint63); (51%uint63, 24%uint63); (53%uint63, 25%uint63); (55%uint63, 26%uint63); (57%uint63, 27%uint63); (59%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 29%uint63); (37%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 38%uint63); (31%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 44%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 45%uint63); (62%uint63, 21%uint63); (2%uint63, 47%uint63); (62%uint63, 21%uint63); (2%uint63, 48%uint63); (62%uint63, 21%uint63); (2%uint63, 50%uint63); (2%uint63, 30%uint63); (2%uint63, 52%uint63); (2%uint63, 33%uint63); (2%uint63, 54%uint63); (2%uint63, 34%uint63); (2%uint63, 54%uint63); (2%uint63, 35%uint63); (20%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 59%uint63); (7%uint63, 60%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 61%uint63); (9%uint63, 62%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (12%uint63, 63%uint63); (13%uint63, 63%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (51%uint63, 22%uint63); (53%uint63, 23%uint63); (54%uint63, 24%uint63); (55%uint63, 25%uint63); (57%uint63, 26%uint63); (57%uint63, 27%uint63); (57%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (52%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (45%uint63, 62%uint63); (47%uint63, 62%uint63); (49%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (4%uint63, 56%uint63); (4%uint63, 56%uint63); (42%uint63, 63%uint63); (4%uint63, 44%uint63); (43%uint63, 63%uint63); (4%uint63, 46%uint63); (43%uint63, 63%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 30%uint63); (4%uint63, 37%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (17%uint63, 63%uint63); (4%uint63, 34%uint63); (4%uint63, 38%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 39%uint63); (7%uint63, 41%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 42%uint63); (15%uint63, 43%uint63); (16%uint63, 44%uint63); (17%uint63, 45%uint63); (2%uint63, 10%uint63); (18%uint63, 46%uint63); (19%uint63, 47%uint63); (2%uint63, 11%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 47%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (48%uint63, 41%uint63); (30%uint63, 60%uint63); (49%uint63, 41%uint63); (30%uint63, 61%uint63); (30%uint63, 62%uint63); (30%uint63, 63%uint63); (30%uint63, 63%uint63); (30%uint63, 63%uint63); (30%uint63, 63%uint63); (30%uint63, 63%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (19%uint63, 47%uint63); (50%uint63, 41%uint63); (51%uint63, 41%uint63); (52%uint63, 41%uint63); (53%uint63, 41%uint63); (53%uint63, 41%uint63); (31%uint63, 23%uint63); (31%uint63, 23%uint63); (31%uint63, 23%uint63); (31%uint63, 23%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (58%uint63, 21%uint63); (2%uint63, 17%uint63); (60%uint63, 21%uint63); (2%uint63, 17%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 38%uint63); (41%uint63, 21%uint63); (2%uint63, 40%uint63); (41%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 52%uint63); (2%uint63, 43%uint63); (2%uint63, 54%uint63); (2%uint63, 44%uint63); (2%uint63, 56%uint63); (2%uint63, 44%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 39%uint63); (54%uint63, 21%uint63); (2%uint63, 41%uint63); (56%uint63, 21%uint63); (2%uint63, 43%uint63); (56%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (19%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (45%uint63, 21%uint63); (38%uint63, 21%uint63); (2%uint63, 48%uint63); (40%uint63, 21%uint63); (2%uint63, 48%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 52%uint63); (9%uint63, 53%uint63); (12%uint63, 57%uint63); (13%uint63, 59%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 61%uint63); (17%uint63, 63%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (19%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 63%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (55%uint63, 59%uint63); (55%uint63, 59%uint63); (55%uint63, 59%uint63); (2%uint63, 15%uint63); (55%uint63, 59%uint63); (2%uint63, 15%uint63); (55%uint63, 59%uint63); (54%uint63, 53%uint63); (56%uint63, 53%uint63); (58%uint63, 53%uint63); (60%uint63, 53%uint63); (62%uint63, 53%uint63); (62%uint63, 53%uint63); (62%uint63, 53%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (2%uint63, 38%uint63); (2%uint63, 11%uint63); (2%uint63, 39%uint63); (30%uint63, 22%uint63); (2%uint63, 40%uint63); (30%uint63, 22%uint63); (2%uint63, 42%uint63); (30%uint63, 22%uint63); (2%uint63, 44%uint63); (30%uint63, 22%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (35%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (53%uint63, 21%uint63); (2%uint63, 36%uint63); (54%uint63, 21%uint63); (2%uint63, 37%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (60%uint63, 21%uint63); (2%uint63, 51%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (45%uint63, 21%uint63); (2%uint63, 52%uint63); (46%uint63, 21%uint63); (2%uint63, 52%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (43%uint63, 26%uint63); (45%uint63, 27%uint63); (46%uint63, 28%uint63); (48%uint63, 29%uint63); (48%uint63, 29%uint63); (2%uint63, 31%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 33%uint63); (2%uint63, 52%uint63); (2%uint63, 59%uint63); (2%uint63, 53%uint63); (19%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 60%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 61%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (38%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (30%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (2%uint63, 40%uint63); (36%uint63, 21%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (44%uint63, 25%uint63); (46%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (2%uint63, 31%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 32%uint63); (55%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 54%uint63); (2%uint63, 61%uint63); (2%uint63, 56%uint63); (2%uint63, 62%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (30%uint63, 21%uint63); (2%uint63, 39%uint63); (33%uint63, 21%uint63); (2%uint63, 39%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (33%uint63, 24%uint63); (35%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 46%uint63); (2%uint63, 62%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 31%uint63); (52%uint63, 21%uint63); (2%uint63, 31%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_059_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_1LC0RC_1RG0LB_0LE---_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0RA_1RC0LC_1LG0RB_0RE---_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LC0RD_1RE0LC_1LF0RB_1LA0LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_0RC0LD_1LE0RC_1RF0LB_1RA0RE_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0LA_1LE---_1LF0LG_1LA0RG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0RA_1RE---_1RF0RG_1RA0LG_1LF0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0LC_1LE---_1LF0LG_1LA0RG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0RC_1RE---_1RF0RG_1RA0LG_1LF0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_059_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0RF_1RE0LB_1LA0LA_0LF0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0LF_1LE0RB_1RA0RA_0RF0LA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RA_0RE0RD_1LF1LC_0LA0LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LA_0LE0LD_1RF1RC_0RA0RF_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LA0LF_0LD0RC_1LE0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LE_1RA0RF_0RD0LC_1RE0LA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_07 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0LF_1RE0RA_---0RF_1LC0RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0RF_1LE0LA_---0LF_1RC0LG_0LD1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1LD_1LC0RG_0RA0LC_1RD0LD_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1RD_1RC0LG_0LA0RC_1LD0RD_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_09 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RF0RD_1LE---_1RA0RB_0RE0LG_0LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LC_1LF0LD_1RE---_1LA0LB_0LE0RG_0RB1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_059_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LA0RG_1RF0RD_1LG0RF_1RC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LE_---1RD_1RA0LG_1LF0LD_1RG0LF_1LC0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RA1LD_1LB1RG_---1RF_0RC0RD_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LE_1LA1RD_1RB1LG_---1LF_0LC0LD_1RB0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_12 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD1LC_0LE0LA_1RA0RA_0RG1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LF_1RD1RC_0RE0RA_1LA0LA_0LG1LE_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_13 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_1LC0RA_1RF0LA_1LA0RE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_1RC0LA_1LF0RA_1RA0LE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_1LC1LA_1RF0LA_1LA0RE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_1RC1RA_1LF0RA_1RA0LE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_15 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LB0RD_0RE---_1LF0RF_1RG0LF_0RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC1LA_1RB0LD_0LE---_1RF0LF_1LG0RF_0LB1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_16 : ~halts (TM_from_str "1RB1LF_0LC1RB_1RB1RD_0RE0RC_0LF1RG_1LA1LD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC1LB_1LB1LD_0LE0LC_0RF1LG_1RA1RD_---0RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_17 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RA1RD_1RE1RD_0LA0RC_1LE1LA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0RC1LG_1LA1LD_1LE1LD_0RA0LC_1RE1RA_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_18 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_0RE1RF_1LE1RA_0LG1RC_0LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_0LE1LF_1RE1LA_0RG1LC_0RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_19 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_0RE1RF_1LE1RA_0LG1RC_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_0LE1LF_1RE1LA_0RG1LC_0RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_20 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_0RE1RF_1LE1RA_0LG1RC_1RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_0LE1LF_1RE1LA_0RG1LC_1LB0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_21 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_0RE1RF_1LE1RA_0LG1RC_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_0LE1LF_1RE1LA_0RG1LC_1LE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_22 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_0RE1RF_1LE1RA_0LG1RC_1RF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_0LE1LF_1RE1LA_0RG1LC_1LF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_23 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LG_1LE0RE_0LF0RG_1RG0LE_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RG_1RE0LE_0RF0LG_1LG0RE_0RA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_24 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RA_1RE0RD_0LA0LE_0RC1LG_0LF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LA_1LE0LD_0RA0RE_0LC1RG_0RF1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_25 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD0RD_1RE0RG_---1LA_0LA1LB_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD0LD_1LE0LG_---1RA_0RA1RB_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_26 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD0RD_1RE0RG_---1LA_0LA1LB_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD0LD_1LE0LG_---1RA_0RA1RB_1LA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_27 : ~halts (TM_from_str "1RB1LF_0RC0LC_1RD0RG_0RE---_1RF1LA_1LA0LA_0LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0RC_1LD0LG_0LE---_1LF1RA_1RA0RA_0RC1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_28 : ~halts (TM_from_str "1RB1LF_0RC0LE_0LD1RD_1RE---_1RF0LB_1LE0RG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0RE_0RD1LD_1LE---_1LF0RB_1RE0LG_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_059_29 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LG_1LB1RG_0LA0RE_0LE0RC_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RG_1RB1LG_0RA0LE_0RE0LC_1RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_059_30 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LB1RD_0LE0RG_1RC1RE_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1RB1LD_0RE0LG_1LC1LE_0RA0RB_0RF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_31 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RE_0RC0LA_1RC0RG_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LE_0LC0RA_1LC0LG_0RA0RB_0RF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_059_32 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RG_1RE0LA_---0LD_0LA0LB_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LG_1LE0RA_---0RD_0RA0RB_1LC0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_059_33 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LB_1RE0RG_1LB1RD_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0RB_1LE0LG_1RB1LD_0RA0RB_0RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_059_34 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LE_1LE0RG_1RA1LA_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0RE_1RE0LG_1LA1RA_0RA0RB_0RF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_35 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LE_1LE0RG_1RA1LF_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0RE_1RE0LG_1LA1RF_0RA0RB_0RF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_36 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LE_1LE0RG_1RA1LF_0LE0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0RE_1RE0LG_1LA1RF_0RE0RB_0RF---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_37 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LA1RC_0LA0LB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RA1LC_0RA0RB_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_38 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LB1RC_0LA0LB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RB1LC_0RA0RB_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_39 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LD0RF_0LA0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RD0LF_0RA0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_40 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LD1RB_0LA0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RD1LB_0RA0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_41 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LD1RB_1RC0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RD1LB_1LC0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_42 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1RE0LA_1LD1RC_0LA0LB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD0LG_1LE0RA_1RD1LC_0RA0RB_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_43 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LA0RG_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RA0LG_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_44 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LA0RG_1RC0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RA0LG_1LC0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_45 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LA1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RA1LG_0RA0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_46 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LA1RG_1RC0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RA1LG_1LC0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_47 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LB0RG_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RB0LG_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_48 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LB0RG_1RC0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RB0LG_1LC0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_49 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LB1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RB1LG_0RA0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_50 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LB1RG_1RC0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RB1LG_1LC0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_51 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LD0RG_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RD0LG_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_52 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LD0RG_1RC0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RD0LG_1LC0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_53 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LD1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RD1LG_0RA0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_54 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LA_1LD1RG_1RC0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RA_1RD1LG_1LC0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_55 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LD_1LB0RG_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RD_1RB0LG_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_56 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0LD_1LB1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0RD_1RB1LG_0RA0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_57 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0RG_1LB0RF_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0LG_1RB0LF_0RA0RB_0RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_58 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LD_1RE0RG_1LB1RB_0LA0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1RD_1LE0LG_1RB1LB_0RA0RB_0RF---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_59 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LD1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RD1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_60 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LE1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RE1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_61 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LE1RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RE1LB_0RA0RB_1LC---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_62 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0LC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0RC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_63 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0LD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0RD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_64 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0LE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0RE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_65 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0LG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0RG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_66 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_67 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_68 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0RC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0LC_0RA0RB_1LC---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_69 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF0RG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF0LG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_70 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_71 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_72 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_73 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_74 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_75 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1LG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1RG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_76 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_77 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1LB_0RA0RB_1LC---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_78 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_79 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_80 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LA_1LF1RG_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RA_1RF1LG_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_81 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LE_1LD1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RE_1RD1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_82 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LE_1LF1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RE_1RF1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_83 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_0RE0LE_1LF1RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_0LE0RE_1RF1LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_84 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0LA_1LB1RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1RE0RA_1RB1LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_85 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0LA_1LD1RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1RE0RA_1RD1LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_86 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_059_87 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0RB_0RA0RB_1LC---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_88 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0LC_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0RC_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_89 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_90 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0RB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0LB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_91 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0RE_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0LE_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_92 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA0RF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA0LF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_93 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_94 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RB_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_95 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LD_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RD_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_96 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LD_0RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RD_0LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_97 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LD_1RE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RD_1LE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_98 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1LF_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1RF_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_059_99 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE0LA_1LA1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1LE0RA_1RA1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
