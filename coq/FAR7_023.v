(* FAR7_023.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 23/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 30%uint63); (13%uint63, 3%uint63); (15%uint63, 4%uint63); (17%uint63, 5%uint63); (18%uint63, 6%uint63); (20%uint63, 7%uint63); (21%uint63, 8%uint63); (23%uint63, 9%uint63); (25%uint63, 10%uint63); (27%uint63, 11%uint63); (27%uint63, 11%uint63); (49%uint63, 31%uint63); (14%uint63, 39%uint63); (56%uint63, 32%uint63); (16%uint63, 40%uint63); (56%uint63, 33%uint63); (19%uint63, 41%uint63); (22%uint63, 42%uint63); (56%uint63, 34%uint63); (24%uint63, 43%uint63); (26%uint63, 44%uint63); (56%uint63, 35%uint63); (28%uint63, 45%uint63); (56%uint63, 36%uint63); (29%uint63, 46%uint63); (56%uint63, 37%uint63); (29%uint63, 46%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (47%uint63, 53%uint63); (48%uint63, 58%uint63); (51%uint63, 58%uint63); (54%uint63, 58%uint63); (54%uint63, 58%uint63); (54%uint63, 58%uint63); (54%uint63, 58%uint63); (54%uint63, 58%uint63); (54%uint63, 58%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (47%uint63, 53%uint63); (50%uint63, 57%uint63); (52%uint63, 61%uint63); (49%uint63, 59%uint63); (60%uint63, 32%uint63); (55%uint63, 61%uint63); (62%uint63, 32%uint63); (15%uint63, 4%uint63); (55%uint63, 61%uint63); (62%uint63, 32%uint63); (49%uint63, 59%uint63); (47%uint63, 53%uint63); (15%uint63, 4%uint63); (48%uint63, 58%uint63); (49%uint63, 59%uint63); (47%uint63, 53%uint63); (49%uint63, 59%uint63); (18%uint63, 6%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (19%uint63, 6%uint63); (5%uint63, 12%uint63); (21%uint63, 9%uint63); (22%uint63, 10%uint63); (4%uint63, 7%uint63); (8%uint63, 23%uint63); (39%uint63, 30%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (13%uint63, 24%uint63); (16%uint63, 27%uint63); (59%uint63, 43%uint63); (15%uint63, 32%uint63); (59%uint63, 45%uint63); (22%uint63, 20%uint63); (18%uint63, 35%uint63); (59%uint63, 49%uint63); (19%uint63, 6%uint63); (4%uint63, 17%uint63); (19%uint63, 6%uint63); (19%uint63, 6%uint63); (31%uint63, 27%uint63); (34%uint63, 27%uint63); (28%uint63, 50%uint63); (29%uint63, 51%uint63); (42%uint63, 48%uint63); (59%uint63, 49%uint63); (59%uint63, 49%uint63); (4%uint63, 14%uint63); (22%uint63, 41%uint63); (38%uint63, 27%uint63); (36%uint63, 56%uint63); (22%uint63, 44%uint63); (40%uint63, 27%uint63); (59%uint63, 49%uint63); (36%uint63, 56%uint63); (22%uint63, 46%uint63); (19%uint63, 6%uint63); (22%uint63, 47%uint63); (4%uint63, 25%uint63); (22%uint63, 20%uint63); (4%uint63, 14%uint63); (4%uint63, 26%uint63); (4%uint63, 14%uint63); (4%uint63, 33%uint63); (4%uint63, 37%uint63); (61%uint63, 48%uint63); (4%uint63, 14%uint63); (63%uint63, 27%uint63); (63%uint63, 27%uint63); (39%uint63, 30%uint63); (39%uint63, 30%uint63); (39%uint63, 30%uint63); (39%uint63, 30%uint63); (63%uint63, 27%uint63); (58%uint63, 35%uint63); (59%uint63, 49%uint63); (19%uint63, 6%uint63); (62%uint63, 35%uint63); (22%uint63, 20%uint63); (59%uint63, 49%uint63); (22%uint63, 47%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (22%uint63, 9%uint63); (32%uint63, 13%uint63); (10%uint63, 19%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (32%uint63, 13%uint63); (10%uint63, 23%uint63); (10%uint63, 37%uint63); (10%uint63, 45%uint63); (10%uint63, 46%uint63); (10%uint63, 53%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (10%uint63, 53%uint63); (11%uint63, 31%uint63); (59%uint63, 33%uint63); (60%uint63, 34%uint63); (61%uint63, 35%uint63); (62%uint63, 36%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (10%uint63, 53%uint63); (15%uint63, 38%uint63); (15%uint63, 39%uint63); (15%uint63, 40%uint63); (15%uint63, 41%uint63); (11%uint63, 54%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (62%uint63, 51%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (11%uint63, 56%uint63); (11%uint63, 63%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (15%uint63, 41%uint63); (15%uint63, 41%uint63); (11%uint63, 63%uint63); (12%uint63, 27%uint63); (18%uint63, 8%uint63); (12%uint63, 27%uint63); (18%uint63, 8%uint63); (18%uint63, 8%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (12%uint63, 27%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 26%uint63); (11%uint63, 31%uint63); (11%uint63, 33%uint63); (11%uint63, 41%uint63); (11%uint63, 42%uint63); (11%uint63, 42%uint63); (12%uint63, 53%uint63); (12%uint63, 54%uint63); (12%uint63, 55%uint63); (12%uint63, 56%uint63); (15%uint63, 45%uint63); (12%uint63, 57%uint63); (15%uint63, 47%uint63); (15%uint63, 49%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (12%uint63, 58%uint63); (15%uint63, 52%uint63); (12%uint63, 59%uint63); (14%uint63, 25%uint63); (19%uint63, 61%uint63); (14%uint63, 27%uint63); (19%uint63, 61%uint63); (14%uint63, 28%uint63); (14%uint63, 29%uint63); (14%uint63, 30%uint63); (12%uint63, 60%uint63); (12%uint63, 60%uint63); (14%uint63, 32%uint63); (14%uint63, 32%uint63); (16%uint63, 62%uint63); (18%uint63, 35%uint63); (16%uint63, 63%uint63); (18%uint63, 37%uint63); (16%uint63, 63%uint63); (18%uint63, 37%uint63); (16%uint63, 63%uint63); (16%uint63, 63%uint63); (13%uint63, 34%uint63); (13%uint63, 36%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 40%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 44%uint63); (20%uint63, 10%uint63); (17%uint63, 46%uint63); (17%uint63, 48%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 4%uint63); (12%uint63, 5%uint63); (14%uint63, 6%uint63); (15%uint63, 7%uint63); (40%uint63, 13%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (8%uint63, 20%uint63); (8%uint63, 23%uint63); (8%uint63, 25%uint63); (40%uint63, 21%uint63); (8%uint63, 27%uint63); (8%uint63, 29%uint63); (9%uint63, 18%uint63); (9%uint63, 19%uint63); (10%uint63, 31%uint63); (10%uint63, 32%uint63); (9%uint63, 22%uint63); (40%uint63, 59%uint63); (10%uint63, 36%uint63); (9%uint63, 24%uint63); (10%uint63, 37%uint63); (9%uint63, 26%uint63); (10%uint63, 39%uint63); (9%uint63, 28%uint63); (10%uint63, 43%uint63); (9%uint63, 30%uint63); (10%uint63, 47%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (57%uint63, 50%uint63); (58%uint63, 51%uint63); (62%uint63, 54%uint63); (11%uint63, 49%uint63); (11%uint63, 53%uint63); (62%uint63, 54%uint63); (11%uint63, 55%uint63); (8%uint63, 56%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (11%uint63, 61%uint63); (14%uint63, 35%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (11%uint63, 61%uint63); (14%uint63, 38%uint63); (12%uint63, 44%uint63); (40%uint63, 13%uint63); (40%uint63, 13%uint63); (14%uint63, 38%uint63); (12%uint63, 48%uint63); (40%uint63, 13%uint63); (12%uint63, 52%uint63); (9%uint63, 60%uint63); (8%uint63, 29%uint63); (8%uint63, 29%uint63); (40%uint63, 59%uint63); (10%uint63, 47%uint63); (12%uint63, 52%uint63); (8%uint63, 29%uint63); (40%uint63, 59%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (38%uint63, 6%uint63); (39%uint63, 7%uint63); (5%uint63, 25%uint63); (43%uint63, 8%uint63); (40%uint63, 17%uint63); (41%uint63, 23%uint63); (42%uint63, 24%uint63); (49%uint63, 12%uint63); (50%uint63, 14%uint63); (51%uint63, 15%uint63); (44%uint63, 29%uint63); (52%uint63, 16%uint63); (45%uint63, 30%uint63); (46%uint63, 31%uint63); (47%uint63, 32%uint63); (55%uint63, 26%uint63); (48%uint63, 33%uint63); (53%uint63, 18%uint63); (54%uint63, 21%uint63); (48%uint63, 33%uint63); (54%uint63, 21%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (9%uint63, 25%uint63); (10%uint63, 25%uint63); (11%uint63, 25%uint63); (13%uint63, 25%uint63); (57%uint63, 34%uint63); (57%uint63, 35%uint63); (57%uint63, 36%uint63); (57%uint63, 37%uint63); (57%uint63, 37%uint63); (19%uint63, 25%uint63); (20%uint63, 25%uint63); (22%uint63, 25%uint63); (22%uint63, 25%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (38%uint63, 6%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (38%uint63, 6%uint63); (43%uint63, 60%uint63); (43%uint63, 62%uint63); (43%uint63, 63%uint63); (57%uint63, 28%uint63); (57%uint63, 28%uint63); (42%uint63, 58%uint63); (57%uint63, 28%uint63); (42%uint63, 59%uint63); (42%uint63, 61%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (23%uint63, 13%uint63); (5%uint63, 15%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (42%uint63, 19%uint63); (43%uint63, 20%uint63); (44%uint63, 21%uint63); (45%uint63, 22%uint63); (39%uint63, 61%uint63); (50%uint63, 28%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (6%uint63, 27%uint63); (54%uint63, 31%uint63); (55%uint63, 32%uint63); (56%uint63, 33%uint63); (57%uint63, 34%uint63); (5%uint63, 29%uint63); (7%uint63, 9%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (60%uint63, 37%uint63); (6%uint63, 36%uint63); (50%uint63, 35%uint63); (46%uint63, 61%uint63); (47%uint63, 61%uint63); (48%uint63, 61%uint63); (49%uint63, 61%uint63); (60%uint63, 37%uint63); (7%uint63, 14%uint63); (49%uint63, 61%uint63); (50%uint63, 35%uint63); (5%uint63, 41%uint63); (7%uint63, 30%uint63); (6%uint63, 40%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 51%uint63); (5%uint63, 52%uint63); (5%uint63, 53%uint63); (5%uint63, 53%uint63); (5%uint63, 18%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (7%uint63, 38%uint63); (7%uint63, 38%uint63); (5%uint63, 29%uint63); (39%uint63, 61%uint63); (50%uint63, 28%uint63); (50%uint63, 28%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (13%uint63, 9%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (38%uint63, 61%uint63); (44%uint63, 20%uint63); (45%uint63, 21%uint63); (46%uint63, 22%uint63); (5%uint63, 34%uint63); (47%uint63, 23%uint63); (49%uint63, 32%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (51%uint63, 26%uint63); (52%uint63, 27%uint63); (53%uint63, 28%uint63); (54%uint63, 29%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (40%uint63, 62%uint63); (41%uint63, 63%uint63); (42%uint63, 63%uint63); (43%uint63, 63%uint63); (7%uint63, 12%uint63); (7%uint63, 14%uint63); (58%uint63, 35%uint63); (49%uint63, 36%uint63); (6%uint63, 37%uint63); (43%uint63, 63%uint63); (58%uint63, 35%uint63); (7%uint63, 15%uint63); (5%uint63, 48%uint63); (49%uint63, 36%uint63); (5%uint63, 55%uint63); (5%uint63, 56%uint63); (5%uint63, 57%uint63); (5%uint63, 57%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (6%uint63, 50%uint63); (5%uint63, 19%uint63); (7%uint63, 33%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (6%uint63, 59%uint63); (6%uint63, 60%uint63); (6%uint63, 60%uint63); (5%uint63, 34%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (14%uint63, 7%uint63); (15%uint63, 9%uint63); (6%uint63, 5%uint63); (10%uint63, 8%uint63); (19%uint63, 16%uint63); (12%uint63, 26%uint63); (11%uint63, 17%uint63); (13%uint63, 27%uint63); (28%uint63, 20%uint63); (31%uint63, 22%uint63); (42%uint63, 36%uint63); (43%uint63, 37%uint63); (14%uint63, 7%uint63); (14%uint63, 7%uint63); (18%uint63, 41%uint63); (21%uint63, 23%uint63); (59%uint63, 40%uint63); (14%uint63, 7%uint63); (29%uint63, 60%uint63); (31%uint63, 45%uint63); (34%uint63, 60%uint63); (57%uint63, 38%uint63); (53%uint63, 63%uint63); (56%uint63, 63%uint63); (6%uint63, 30%uint63); (6%uint63, 32%uint63); (14%uint63, 7%uint63); (59%uint63, 40%uint63); (10%uint63, 33%uint63); (14%uint63, 7%uint63); (10%uint63, 35%uint63); (24%uint63, 51%uint63); (59%uint63, 40%uint63); (25%uint63, 55%uint63); (48%uint63, 27%uint63); (49%uint63, 27%uint63); (57%uint63, 38%uint63); (56%uint63, 63%uint63); (61%uint63, 27%uint63); (6%uint63, 47%uint63); (14%uint63, 7%uint63); (14%uint63, 7%uint63); (31%uint63, 45%uint63); (52%uint63, 60%uint63); (31%uint63, 45%uint63); (10%uint63, 50%uint63); (43%uint63, 37%uint63); (43%uint63, 37%uint63); (39%uint63, 55%uint63); (44%uint63, 23%uint63); (59%uint63, 40%uint63); (14%uint63, 7%uint63); (59%uint63, 40%uint63); (46%uint63, 23%uint63); (14%uint63, 7%uint63); (31%uint63, 45%uint63); (59%uint63, 40%uint63); (14%uint63, 7%uint63); (6%uint63, 47%uint63); (43%uint63, 37%uint63); (56%uint63, 63%uint63); (34%uint63, 60%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1LA0LA_0RF0RE_1RC1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_1RA0RA_0LF0LE_1LC1LG_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_01 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1RC1RB_1RF1LE_0RG1LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_1LC1LB_1LF1RE_0LG1RA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0LE0RF_1LA0LC_1RG---_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RD_0RE0LF_1RA0RC_1LG---_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0LE0RF_1LA0LC_1RG---_0RC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RD_0RE0LF_1RA0RC_1LG---_0LC1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_---0RB_1RF1LE_0RG1LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LD1RC_---0LB_1LF1RE_0LG1RA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_05 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA0RF_0LD1RD_0RG0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA0LF_0RD1LD_0LG0LA_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0RC_1LA0RF_0LB1LD_0LA1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD0LC_1RA0LF_0RB1RD_0RA1LG_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0RC_1LA0RF_0LB1LD_0RC1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD0LC_1RA0LF_0RB1RD_0LC1LG_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1LC_1LA1RA_1RF1LE_0RG1LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD1RC_1RA1LA_1LF1RE_0LG1RA_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA---_1LF0RF_1RE1RG_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0LA---_1RF0LF_1LE1LG_0LE1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA---_1LF1RG_1RE0LC_0LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0LA---_1RF1LG_1LE0RC_0RG0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RG_1LC0RF_1RE1LF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0LA0LG_1RC0LF_1LE1RF_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RE1LD_0RB0RE_1LA0LF_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_1LE1RD_0LB0LE_1RA0RF_0LC0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RE1RD_0RB0RE_1LA0LF_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LD_1LE1LD_0LB0LE_1RA0RF_0LC0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_14 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA0LC_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA0RC_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_15 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA0LC_0LF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA0RC_0RF0RD_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_16 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA0RC_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA0LC_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_17 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA0RD_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA0LD_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_18 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA0RE_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA0LE_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_19 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1LA_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1RA_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_20 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1LC_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1RC_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_21 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1LC_0LF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1RC_0RF0RD_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_22 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1RB_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1LB_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_23 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1RD_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1LD_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_24 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1RG_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1LG_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_25 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1RC1LA_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1LC1RA_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_26 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC0LD_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC0RD_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_27 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC0LD_0LF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC0RD_0RF0RD_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_28 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC1RD_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC1LD_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_29 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC1RD_0LF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC1LD_0RF0RD_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_30 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1LD_1RA1RE_0LF0LC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA1RD_1LA1LE_0RF0RC_1LB0LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_31 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RC0LD_1LE0RF_1LA0LB_0RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LC0RD_1RE0LF_1RA0RB_0LB1LG_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_32 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RE0LD_1LE1LG_0LB0RA_0RD---_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LE0RD_1RE1RG_0RB0LA_0LD---_1LG0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_33 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LB_1RE1RC_0LF0RE_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RB_1LE1LC_0RF0LE_0LA1LG_1RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_34 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0RC_1LA0RG_0LD0LA_1RG---_0RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0LC_1RA0LG_0RD0RA_1LG---_0LC1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_35 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RA0RG_1LA0LA_0RD---_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1RD_0LA0LG_1RA0RA_0LD---_1LC0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_36 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LC0RG_1LA0RB_0RA---_1RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_1RC0LG_1RA0LB_0LA---_1LD1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_37 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE1LD_0LB0RA_0RG1RA_0LD0RC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE1RD_0RB0LA_0LG1LA_0RD0LC_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_38 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RG1LD_0RD0RA_1LA1LD_1RC---_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LG1RD_0LD0LA_1RA1RD_1LC---_1LB0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_39 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LB_0LE---_1RF1LG_0RA0RF_1LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RB_0RE---_1LF1RG_0LA0LF_1RE1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_40 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF1LD_0RE0LA_1RA0LC_0RA---_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LF1RD_0LE0RA_1LA0RC_0LA---_1LF0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_41 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RA_1LF1LE_0LA1LD_0RG0RG_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LA_1RF1RE_0RA1RD_0LG0LG_0LE1LG") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_42 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RB_1LF0RA_0LG0RC_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LF_1RE1LB_1RF0LA_0RG0LC_0RA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_43 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RB_1LF0RA_0LG0RC_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LF_1RE1LB_1RF0LA_0RG0LC_0RA1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_44 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_0LE1LD_0RF0LC_0LA0RA_1RE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_0RE1RD_0LF0RC_0RA0LA_1LE1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_45 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1RE0RG_1LF0RA_0LG1LF_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RD_1LE0LG_1RF0LA_0RG1RF_0RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_46 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LA_0RE0RF_1LF0RG_0LA0LF_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RA_0LE0LF_1RF0LG_0RA0RF_1LD1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_47 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_1RE0RG_1LF0RA_0LG1LF_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_1LE0LG_1RF0LA_0RG1RF_0RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_48 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1RF_1LE0RA_0LA0LD_1RC0LG_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1LF_1RE0LA_0RA0RD_1LC0RG_---1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_49 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RF_1RB1LA_0LF1LE_1RG0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LF_1LB1RA_0RF1RE_1LG0LD_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_50 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1LA_1LB0RG_1RG1LF_0LE0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1RA_1RB0LG_1LG1RF_0RE0RD_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_51 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1LA_1LB0RG_1RG1LF_1RC0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1RA_1RB0LG_1LG1RF_1LC0RD_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_52 : ~halts (TM_from_str "1RB0LE_1RC0LB_0RD1RG_0LE1RD_1LF0RC_1LA0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RB_0LD1LG_0RE1LD_1RF0LC_1RA0RA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_53 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RB_1LA0RG_0LE1LF_0RD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD0LB_1RA0LG_0RE1RF_0LD0RA_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_54 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0RA_0LE---_1LE1LF_0LG1LB_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD0LA_0RE---_1RE1RF_0RG1RB_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_55 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0RA_0LE---_1LF1LB_0LG1LE_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD0LA_0RE---_1RF1RB_0RG1RE_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_56 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1LD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1RD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_57 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1RD_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1LD_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_58 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RA_1LC---_1LE1LF_0LG1LB_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LA_1RC---_1RE1RF_0RG1RB_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_59 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RA_1LC---_1LF1LB_0LG1LE_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LA_1RC---_1RF1RB_0RG1RE_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_60 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD1RF_0RE0LA_0LF0RB_1LB0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RD_0LD1LF_0LE0RA_0RF0LB_1RB0LG_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_61 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_1LE1LD_1LB0RG_---0RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LF_1RE1RD_1RB0LG_---0LG_1LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_62 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RG_1LA0RA_0RF1LF_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LG_1RA0LA_0LF1RF_0RD0RA_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_63 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RG_1LA0RA_1LA1LF_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LG_1RA0LA_1RA1RF_0RD0RA_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_64 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RG_1LE0RF_1LB1LD_---1RB_0RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LG_1RE0LF_1RB1RD_---1LB_0LA1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_65 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD0RG_1LB0RE_1LD0RA_1LE0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RF_0RD0LG_1RB0LE_1RD0LA_1RE0RB_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_66 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD---_1RE0LB_1LA0RD_1RG0LB_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD---_1LE0RB_1RA0LD_1LG0RB_1LF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_67 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF1LC_0LC---_1RE0RB_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD0LA_1LF1RC_0RC---_1LE0LB_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_68 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RD_0RB0RE_1LF0RG_1LA0LF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LD_0LB0LE_1RF0LG_1RA0RF_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_69 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RD_0RB0RE_1LF0RG_1LA0LF_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LD_0LB0LE_1RF0LG_1RA0RF_1LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_70 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1LD1LB_1LA0LA_0RE1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LF_1RD1RB_1RA0RA_0LE1LG_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_71 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RA_1RE0RF_1LA0LF_0LA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LA_1LE0LF_1RA0RF_0RA0LG_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_72 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0LE0RE_1LF1LC_1RB0RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0RE0LE_1RF1RC_1LB0LB_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_73 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0LE0RE_1LF1LC_1RB0RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0RE0LE_1RF1RC_1LB0LF_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_74 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0LE1LD_1LF1LC_1RB0RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0RE1RD_1RF1RC_1LB0LB_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_75 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0LE1LD_1LF1LC_1RB0RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0RE1RD_1RF1RC_1LB0LF_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_76 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0LE0RE_1LF1LC_1RB0RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_0RE0LE_1RF1RC_1LB0LB_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_77 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0LE0RE_1LF1LC_1RB0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_0RE0LE_1RF1RC_1LB0LF_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_78 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0LE1LD_1LF1LC_1RB0RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_0RE1RD_1RF1RC_1LB0LB_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_79 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0LE1LD_1LF1LC_1RB0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_0RE1RD_1RF1RC_1LB0LF_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_80 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_1LF0LE_0RE1LF_1RC0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_1RF0RE_0LE1RF_1LC0RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_81 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RA_1LF0LF_0LA0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0LA_1RF0RF_0RA0RD_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_82 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RF_1LA0RC_0RD0LA_1RB1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LF_1RA0LC_0LD0RA_1LB1LG_1LE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_83 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RF_1LE1RE_1LF1RG_0LA0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD1LF_1RE1LE_1RF1LG_0RA0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_84 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RF_1LE1RE_1LF1RG_0LA0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD1LF_1RE1LE_1RF1LG_0RA0LA_1RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_85 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RF1LC_0LC---_0RC1RG_1RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_1LF1RC_0RC---_0LC1LG_1LE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_86 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1LC_1LA0LC_1RE0RF_0RG0LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1RC_1RA0RC_1LE0LF_0LG0RC_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_87 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_1LB0LE_0RC0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LF_1RB0RE_0LC0RD_0LG0LA_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_88 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_1LB0LE_1RG0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LF_1RB0RE_1LG0RD_0LG0LA_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_89 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RE_1LA0RA_0LD0RF_0LG0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LE_1RA0LA_0RD0LF_0RG0LG_1RD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_90 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RF1LA_1RC1LG_1LA1RA_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LF1RA_1LC1RG_1RA1LA_0RB0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_91 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RG1LA_0RF1LF_0LB0LD_1LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LG1RA_0LF1RF_0RB0RD_1RA1LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_023_92 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD---_0LA1RG_1LF1LE_1LG0LD_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD---_0RA1LG_1RF1RE_1RG0RD_1RA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_023_93 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RF_1LA0RC_0LA1LD_0LG0LF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LF_1RA0LC_0RA1RD_0RG0RF_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_023_94 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LE_1LE0RC_1LA1LD_0LB1RG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0RE_1RE0LC_1RA1RD_0RB1LG_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_95 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_1LE---_1LA0LC_0RG1RA_1LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LA_1RE---_1RA0RC_0LG1LA_1RD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_96 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_1LE1LG_1LA0LC_1RD1RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LA_1RE1RG_1RA0RC_1LD1LA_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_97 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RA_1LE1LA_1LC0LD_0RB0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LA_1RE1RA_1RC0RD_0LB0LG_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_98 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RA_1LE1LA_1LC0LD_0RB1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LA_1RE1RA_1RC0RD_0LB1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_023_99 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LD_1RB0LA_1LC1LA_0RB0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RD_1LB0RA_1RC1RA_0LB0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
