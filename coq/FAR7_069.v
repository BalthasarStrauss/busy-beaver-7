(* FAR7_069.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 69/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (42%uint63, 38%uint63); (43%uint63, 38%uint63); (44%uint63, 38%uint63); (45%uint63, 38%uint63); (46%uint63, 38%uint63); (47%uint63, 38%uint63); (48%uint63, 38%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (16%uint63, 49%uint63); (13%uint63, 37%uint63); (18%uint63, 36%uint63); (20%uint63, 10%uint63); (16%uint63, 49%uint63); (16%uint63, 49%uint63); (16%uint63, 49%uint63); (16%uint63, 49%uint63); (13%uint63, 50%uint63); (13%uint63, 51%uint63); (13%uint63, 52%uint63); (13%uint63, 53%uint63); (13%uint63, 54%uint63); (13%uint63, 55%uint63); (13%uint63, 55%uint63); (19%uint63, 24%uint63); (14%uint63, 41%uint63); (12%uint63, 22%uint63); (18%uint63, 57%uint63); (18%uint63, 57%uint63); (15%uint63, 21%uint63); (42%uint63, 58%uint63); (42%uint63, 59%uint63); (42%uint63, 60%uint63); (42%uint63, 61%uint63); (42%uint63, 62%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (17%uint63, 23%uint63); (14%uint63, 41%uint63); (14%uint63, 41%uint63); (14%uint63, 41%uint63); (14%uint63, 41%uint63); (14%uint63, 41%uint63); (14%uint63, 41%uint63); (42%uint63, 63%uint63); (19%uint63, 24%uint63); (12%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 3%uint63); (12%uint63, 38%uint63); (6%uint63, 11%uint63); (5%uint63, 4%uint63); (5%uint63, 7%uint63); (6%uint63, 13%uint63); (6%uint63, 16%uint63); (6%uint63, 17%uint63); (5%uint63, 8%uint63); (10%uint63, 14%uint63); (5%uint63, 9%uint63); (10%uint63, 15%uint63); (18%uint63, 38%uint63); (19%uint63, 38%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (22%uint63, 38%uint63); (23%uint63, 38%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (10%uint63, 36%uint63); (10%uint63, 36%uint63); (35%uint63, 38%uint63); (37%uint63, 38%uint63); (6%uint63, 31%uint63); (5%uint63, 34%uint63); (37%uint63, 38%uint63); (5%uint63, 34%uint63); (49%uint63, 39%uint63); (51%uint63, 40%uint63); (51%uint63, 43%uint63); (6%uint63, 46%uint63); (6%uint63, 48%uint63); (51%uint63, 43%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (10%uint63, 54%uint63); (6%uint63, 31%uint63); (10%uint63, 55%uint63); (5%uint63, 41%uint63); (6%uint63, 48%uint63); (5%uint63, 42%uint63); (6%uint63, 48%uint63); (6%uint63, 48%uint63); (44%uint63, 38%uint63); (45%uint63, 38%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (51%uint63, 40%uint63); (51%uint63, 40%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (14%uint63, 38%uint63); (15%uint63, 38%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (18%uint63, 38%uint63); (19%uint63, 38%uint63); (5%uint63, 30%uint63); (5%uint63, 33%uint63); (5%uint63, 36%uint63); (5%uint63, 37%uint63); (4%uint63, 35%uint63); (4%uint63, 35%uint63); (8%uint63, 31%uint63); (28%uint63, 38%uint63); (29%uint63, 38%uint63); (8%uint63, 32%uint63); (29%uint63, 38%uint63); (5%uint63, 37%uint63); (8%uint63, 34%uint63); (8%uint63, 34%uint63); (40%uint63, 39%uint63); (41%uint63, 44%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (5%uint63, 47%uint63); (5%uint63, 48%uint63); (41%uint63, 54%uint63); (55%uint63, 38%uint63); (56%uint63, 38%uint63); (8%uint63, 45%uint63); (8%uint63, 46%uint63); (58%uint63, 44%uint63); (59%uint63, 44%uint63); (60%uint63, 44%uint63); (61%uint63, 44%uint63); (61%uint63, 44%uint63); (41%uint63, 54%uint63); (4%uint63, 62%uint63); (4%uint63, 62%uint63); (56%uint63, 38%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (5%uint63, 37%uint63); (5%uint63, 13%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (12%uint63, 3%uint63); (13%uint63, 38%uint63); (58%uint63, 10%uint63); (59%uint63, 11%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (60%uint63, 16%uint63); (61%uint63, 17%uint63); (12%uint63, 14%uint63); (12%uint63, 15%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (18%uint63, 38%uint63); (22%uint63, 38%uint63); (12%uint63, 19%uint63); (12%uint63, 21%uint63); (6%uint63, 20%uint63); (26%uint63, 38%uint63); (61%uint63, 28%uint63); (27%uint63, 38%uint63); (6%uint63, 23%uint63); (61%uint63, 29%uint63); (61%uint63, 30%uint63); (61%uint63, 31%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (6%uint63, 36%uint63); (6%uint63, 36%uint63); (61%uint63, 31%uint63); (35%uint63, 38%uint63); (48%uint63, 39%uint63); (50%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (50%uint63, 49%uint63); (12%uint63, 45%uint63); (12%uint63, 47%uint63); (52%uint63, 38%uint63); (61%uint63, 31%uint63); (54%uint63, 38%uint63); (6%uint63, 40%uint63); (50%uint63, 49%uint63); (6%uint63, 41%uint63); (63%uint63, 44%uint63); (6%uint63, 46%uint63); (63%uint63, 44%uint63); (6%uint63, 46%uint63); (63%uint63, 44%uint63); (63%uint63, 44%uint63); (63%uint63, 44%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (50%uint63, 42%uint63); (6%uint63, 5%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (10%uint63, 14%uint63); (10%uint63, 15%uint63); (22%uint63, 38%uint63); (23%uint63, 38%uint63); (10%uint63, 18%uint63); (10%uint63, 19%uint63); (25%uint63, 38%uint63); (27%uint63, 38%uint63); (7%uint63, 24%uint63); (7%uint63, 26%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (10%uint63, 32%uint63); (6%uint63, 28%uint63); (10%uint63, 33%uint63); (6%uint63, 29%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (10%uint63, 36%uint63); (10%uint63, 36%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (35%uint63, 38%uint63); (7%uint63, 31%uint63); (41%uint63, 39%uint63); (43%uint63, 44%uint63); (7%uint63, 47%uint63); (6%uint63, 40%uint63); (7%uint63, 51%uint63); (6%uint63, 42%uint63); (53%uint63, 44%uint63); (27%uint63, 38%uint63); (27%uint63, 38%uint63); (10%uint63, 45%uint63); (7%uint63, 51%uint63); (7%uint63, 51%uint63); (7%uint63, 51%uint63); (10%uint63, 46%uint63); (27%uint63, 38%uint63); (6%uint63, 42%uint63); (7%uint63, 13%uint63); (6%uint63, 42%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 31%uint63); (6%uint63, 48%uint63); (6%uint63, 49%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (51%uint63, 22%uint63); (52%uint63, 23%uint63); (54%uint63, 24%uint63); (56%uint63, 25%uint63); (57%uint63, 26%uint63); (59%uint63, 27%uint63); (61%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 29%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 62%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (2%uint63, 62%uint63); (43%uint63, 21%uint63); (32%uint63, 21%uint63); (2%uint63, 37%uint63); (35%uint63, 21%uint63); (2%uint63, 39%uint63); (35%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 30%uint63); (2%uint63, 46%uint63); (2%uint63, 31%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 33%uint63); (2%uint63, 49%uint63); (2%uint63, 34%uint63); (2%uint63, 50%uint63); (19%uint63, 21%uint63); (2%uint63, 36%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 10%uint63); (8%uint63, 15%uint63); (9%uint63, 16%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (13%uint63, 17%uint63); (14%uint63, 18%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (37%uint63, 33%uint63); (20%uint63, 28%uint63); (22%uint63, 29%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (37%uint63, 34%uint63); (37%uint63, 35%uint63); (37%uint63, 36%uint63); (37%uint63, 42%uint63); (22%uint63, 29%uint63); (4%uint63, 19%uint63); (22%uint63, 29%uint63); (4%uint63, 21%uint63); (44%uint63, 18%uint63); (47%uint63, 18%uint63); (48%uint63, 18%uint63); (49%uint63, 18%uint63); (49%uint63, 18%uint63); (37%uint63, 45%uint63); (37%uint63, 51%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (38%uint63, 33%uint63); (39%uint63, 33%uint63); (40%uint63, 33%uint63); (41%uint63, 33%uint63); (4%uint63, 50%uint63); (4%uint63, 52%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (4%uint63, 55%uint63); (43%uint63, 33%uint63); (4%uint63, 58%uint63); (4%uint63, 30%uint63); (46%uint63, 33%uint63); (4%uint63, 59%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 32%uint63); (57%uint63, 16%uint63); (56%uint63, 33%uint63); (60%uint63, 16%uint63); (61%uint63, 16%uint63); (62%uint63, 16%uint63); (63%uint63, 16%uint63); (4%uint63, 59%uint63); (4%uint63, 23%uint63); (63%uint63, 16%uint63); (63%uint63, 16%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (33%uint63, 30%uint63); (34%uint63, 32%uint63); (39%uint63, 38%uint63); (46%uint63, 42%uint63); (46%uint63, 42%uint63); (46%uint63, 42%uint63); (46%uint63, 42%uint63); (46%uint63, 42%uint63); (46%uint63, 42%uint63); (13%uint63, 31%uint63); (49%uint63, 44%uint63); (13%uint63, 35%uint63); (11%uint63, 36%uint63); (11%uint63, 37%uint63); (57%uint63, 54%uint63); (50%uint63, 58%uint63); (52%uint63, 59%uint63); (13%uint63, 43%uint63); (11%uint63, 41%uint63); (63%uint63, 62%uint63); (52%uint63, 59%uint63); (13%uint63, 55%uint63); (57%uint63, 54%uint63); (15%uint63, 40%uint63); (52%uint63, 59%uint63); (11%uint63, 45%uint63); (63%uint63, 62%uint63); (46%uint63, 42%uint63); (11%uint63, 48%uint63); (11%uint63, 60%uint63); (57%uint63, 54%uint63); (11%uint63, 61%uint63); (57%uint63, 54%uint63); (15%uint63, 47%uint63); (57%uint63, 54%uint63); (46%uint63, 42%uint63); (11%uint63, 56%uint63); (13%uint63, 51%uint63); (13%uint63, 53%uint63); (52%uint63, 59%uint63); (52%uint63, 59%uint63); (17%uint63, 7%uint63); (11%uint63, 26%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (34%uint63, 31%uint63); (35%uint63, 33%uint63); (39%uint63, 38%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (47%uint63, 46%uint63); (13%uint63, 30%uint63); (50%uint63, 48%uint63); (13%uint63, 32%uint63); (11%uint63, 36%uint63); (11%uint63, 37%uint63); (55%uint63, 52%uint63); (56%uint63, 53%uint63); (13%uint63, 44%uint63); (11%uint63, 51%uint63); (16%uint63, 63%uint63); (13%uint63, 54%uint63); (50%uint63, 48%uint63); (50%uint63, 48%uint63); (50%uint63, 48%uint63); (11%uint63, 60%uint63); (15%uint63, 40%uint63); (11%uint63, 59%uint63); (15%uint63, 49%uint63); (16%uint63, 63%uint63); (11%uint63, 61%uint63); (56%uint63, 53%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (50%uint63, 48%uint63); (11%uint63, 57%uint63); (11%uint63, 58%uint63); (56%uint63, 53%uint63); (56%uint63, 53%uint63); (45%uint63, 41%uint63); (56%uint63, 53%uint63); (45%uint63, 41%uint63); (45%uint63, 41%uint63); (17%uint63, 7%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (21%uint63, 12%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (2%uint63, 30%uint63); (3%uint63, 30%uint63); (4%uint63, 30%uint63); (5%uint63, 30%uint63); (6%uint63, 30%uint63); (7%uint63, 30%uint63); (8%uint63, 30%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (10%uint63, 30%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (45%uint63, 33%uint63); (46%uint63, 34%uint63); (47%uint63, 35%uint63); (48%uint63, 36%uint63); (49%uint63, 37%uint63); (50%uint63, 38%uint63); (50%uint63, 38%uint63); (22%uint63, 60%uint63); (22%uint63, 61%uint63); (26%uint63, 17%uint63); (26%uint63, 17%uint63); (26%uint63, 17%uint63); (26%uint63, 17%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (28%uint63, 59%uint63); (28%uint63, 59%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (10%uint63, 30%uint63); (53%uint63, 30%uint63); (54%uint63, 30%uint63); (55%uint63, 30%uint63); (41%uint63, 30%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (58%uint63, 22%uint63); (59%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (42%uint63, 21%uint63); (46%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (52%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (43%uint63, 21%uint63); (2%uint63, 54%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (45%uint63, 4%uint63); (46%uint63, 4%uint63); (47%uint63, 4%uint63); (51%uint63, 4%uint63); (53%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (13%uint63, 36%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 52%uint63); (12%uint63, 44%uint63); (11%uint63, 57%uint63); (11%uint63, 57%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (12%uint63, 44%uint63); (17%uint63, 62%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (18%uint63, 55%uint63); (18%uint63, 56%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (41%uint63, 62%uint63); (42%uint63, 62%uint63); (43%uint63, 62%uint63); (47%uint63, 62%uint63); (49%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (11%uint63, 54%uint63); (13%uint63, 36%uint63); (11%uint63, 58%uint63); (11%uint63, 58%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 48%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (12%uint63, 48%uint63); (63%uint63, 7%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (15%uint63, 5%uint63); (11%uint63, 27%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (35%uint63, 21%uint63); (38%uint63, 22%uint63); (39%uint63, 23%uint63); (52%uint63, 24%uint63); (54%uint63, 25%uint63); (62%uint63, 26%uint63); (62%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 56%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (37%uint63, 34%uint63); (49%uint63, 40%uint63); (41%uint63, 33%uint63); (16%uint63, 31%uint63); (14%uint63, 32%uint63); (35%uint63, 46%uint63); (61%uint63, 59%uint63); (39%uint63, 23%uint63); (35%uint63, 47%uint63); (35%uint63, 48%uint63); (18%uint63, 36%uint63); (54%uint63, 25%uint63); (49%uint63, 40%uint63); (49%uint63, 40%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (62%uint63, 27%uint63); (16%uint63, 42%uint63); (16%uint63, 43%uint63); (35%uint63, 58%uint63); (41%uint63, 50%uint63); (35%uint63, 60%uint63); (41%uint63, 51%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (12%uint63, 30%uint63); (20%uint63, 10%uint63); (12%uint63, 30%uint63); (62%uint63, 29%uint63); (35%uint63, 60%uint63); (14%uint63, 53%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (62%uint63, 21%uint63); (2%uint63, 54%uint63); (62%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 48%uint63); (58%uint63, 21%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_069_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RE_0RA0LE_1RG0LF_0LB1LC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LE_0LA0RE_1LG0RF_0RB1RC_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_01 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0LD_1RA0LE_1RF1LB_0RF0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0RD_1LA0RE_1LF1RB_0LF0LG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_02 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0LD_1RA0LE_1RF1LB_0RF1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0RD_1LA0RE_1LF1RB_0LF1LG_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0LG_1RE0RC_1LB0RA_0LB0RG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA0RG_1LE0LC_1RB0LA_0RB0LG_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA1RG_1RE1RD_0LB0RA_1LE1LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA1LG_1LE1LD_0RB0LA_1RE1RB_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD1RG_1RE1RD_0LB0RA_1LE1LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RF_0RD1LG_1LE1LD_0RB0LA_1RE1RB_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0LD_---1LE_1RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA0RD_---1RE_1LB0LF_1LE1RG_0RF0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_07 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RD_1RA0LE_1LF1LD_1RF0RC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LD_1LA0RE_1RF1RD_1LF0LC_0LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LD_1LE0RA_0RE0LF_1RC0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RD_1RE0LA_0LE0RF_1LC0RC_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_09 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LD_1LE0RA_1RA0LF_0RD0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RD_1RE0LA_1LA0RF_0LD0RC_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LD_1LE0RA_1RA0LF_1RC0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RD_1RE0LA_1LA0RF_1LC0RC_0LC---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_11 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LD_1LE0RA_1RD0LF_1RC0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RD_1RE0LA_1LD0RF_1LC0RC_0LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_12 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0LD_1LE0RA_1RD0LF_1RE0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0RD_1RE0LA_1LD0RF_1LE0RC_0LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RE_1RC1LF_---0RF_1RG0LG_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD0LE_1LC1RF_---0LF_1LG0RG_0LA0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LD_1RA0LF_0RC0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC---_1LD1RD_1LA0RF_0LC0LF_1LE1RG_0RF0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_15 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LD_1RA0LF_0RC0RF_1RE1LG_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC---_1LD1RD_1LA0RF_0LC0LF_1LE1RG_1LC0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_16 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RE1LD_1LB0RA_0RF1LD_1RD0RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RB_1LE1RD_1RB0LA_0LF1RD_1LD0LG_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_17 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LE0LD_1LB0RF_1RA0RG_0RD---_0LB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RE0RD_1RB0LF_1LA0LG_0LD---_0RB1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_18 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LE0LD_1LB0RF_1RA0RG_0RD---_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RE0RD_1RB0LF_1LA0LG_0LD---_0RB1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_19 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LE0LD_1LB0RF_1RA0RG_0RD---_0LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RE0RD_1RB0LF_1LA0LG_0LD---_0RG1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_20 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LE1LD_0LB0RF_1RA0RD_0RA1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RE1RD_0RB0LF_1LA0LD_0LA1LG_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_21 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA1LD_1LC1LE_1RF0RA_---0RG_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LA1RD_1RC1RE_1LF0LA_---0LG_0RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_22 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA1LD_1LC1LE_1RF0RA_0RG0RB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LA1RD_1RC1RE_1LF0LA_0LG0LB_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_23 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA1LD_1LC1LE_1RF0RA_---0RB_1LC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LA1RD_1RC1RE_1LF0LA_---0LB_1RC0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_24 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA1LD_1LC1LE_1RF0RA_---0RB_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LA1RD_1RC1RE_1LF0LA_---0LB_1RC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_25 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RA1LD_1LB0LF_1RB0RG_0LE0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LA_1LA1RD_1RB0RF_1LB0LG_0RE0RB_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_26 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RE1LD_1LB0LF_1RB0RG_0LE0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LA_1LE1RD_1RB0RF_1LB0LG_0RE0RB_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_27 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RA0RD_1LC0RG_1LF1RC_1LB0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LB_1LA0LD_1RC0LG_1RF1LC_1RB0RD_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_28 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RA0LD_1LB1LD_1LF0RB_1RG0RF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LE_1LA0RD_1RB1RD_1RF0LB_1LG0LF_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_29 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD1LB_0RA0LB_0LF0LE_1RD1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD1RB_0LA0RB_0RF0RE_1LD1LG_1RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_30 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RF1LD_1LE0LB_1LF0RG_0RA1LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LF_1LF1RD_1RE0RB_1RF0LG_0LA1RD_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_31 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RA0LD_1LC1LF_1RA---_0LG1LG_1LB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LG_0LA0RD_1RC1RF_1LA---_0RG1RG_1RB0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_32 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE0LD_1LC0LF_0RA1RC_0LE0RC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE0RD_1RC0RF_0LA1LC_0RE0LC_1RD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_33 : ~halts (TM_from_str "1RB1RE_0LC1RB_1RA1LD_1LC1LE_1RF0RA_---0RG_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC1LB_1LA1RD_1RC1RE_1LF0LA_---0LG_0RC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_34 : ~halts (TM_from_str "1RB1RE_0LC1RB_1RA1LD_1LC1LE_1RF0RA_---0RG_1LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC1LB_1LA1RD_1RC1RE_1LF0LA_---0LG_1RA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_35 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LD1LC_1RE0LE_0RF0RA_1LB0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC1LD_1RD1RC_1LE0RE_0LF0LA_1RB0LG_---0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_36 : ~halts (TM_from_str "1RB1RE_0LC1RF_0LD1LC_1LE0LE_1RA0RA_0RG0LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC1LF_0RD1RC_1RE0RE_1LA0LA_0LG0RD_---1LE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_37 : ~halts (TM_from_str "1RB1RE_0LC1RF_0LD1LC_1LE0LE_1RA0RA_1RG0LD_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0RC1LF_0RD1RC_1RE0RE_1LA0LA_1LG0RD_---1RE") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_38 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RE_1RA0LE_1RF0LD_0RG0RF_1LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LE_1LA0RE_1LF0RD_0LG0LF_1RC0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_39 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RC_1LE0LF_1LF1RA_0LG0RG_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LC_1RE0RF_1RF1LA_0RG0LG_0RA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_40 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD0RA_1RE1LF_0RG1LF_0LC0LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RC_1RD0LA_1LE1RF_0LG1RF_0RC0RD_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_41 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LB1LC_0RD0LE_1RF0LG_1RA---_1RD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RB1RC_0LD0RE_1LF0RG_1LA---_1LD1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_42 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_0LA0LF_1LB---_0LB0RE_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD1LG_0RA0RF_1RB---_0RB0LE_1LB0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_43 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0RB0LB_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0LB0RB_1RF0LG_1LC0RF_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_44 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RC_0LE0RA_1RG1LF_1LB1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD1LC_0RE0LA_1LG1RF_1RB1RE_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_45 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RB_0LE0RA_1RG1LF_1LB1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LB_0RE0LA_1LG1RF_1RB1RE_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_46 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RA_1RE1LF_0RG1LF_0LC0LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LA_1LE1RF_0LG1RF_0RC0RD_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_47 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD0LE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RG_1LD0RE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_48 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD1RE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RG_1LD1LE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_49 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD1RF_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RG_1LD1LF_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_50 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1LE0LB_1RA0RF_1LD0LF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0LG_1RE0RB_1LA0LF_1RD0RF_1RA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_51 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1LE0LB_1RA0RF_1LD0LF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0LG_1RE0RB_1LA0LF_1RD0RF_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_52 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1LE0LB_1RA0RF_1LD0LG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0LG_1RE0RB_1LA0LF_1RD0RG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_53 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_1LE0LB_1RA0RF_1LD0LF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD1LG_1RE0RB_1LA0LF_1RD0RF_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_54 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_1LE0LB_1RA0RF_1LD0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD1LG_1RE0RB_1LA0LF_1RD0RF_0LA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_55 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RE_1LA0LG_0RD1LF_---0LC_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0LE_1RA0RG_0LD1RF_---0RC_0RC0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_56 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1RG_1LA0LB_1RA0LF_---1LD_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1LG_1RA0RB_1LA0RF_---1RD_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_57 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RA_0LA0LF_1RF---_1RA1LG_0LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LA_0RA0RF_1LF---_1LA1RG_0RC0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_58 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RA_1LE0RA_0LF0RF_1RG0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LA_1RE0LA_0RF0LF_1LG0RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_59 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LC_1LD0RE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_60 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1RE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LC_1LD1LE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_61 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1RF_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LC_1LD1LF_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_62 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0RA_0LE0LD_1RF0LC_1RG---_1RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD0LA_0RE0RD_1LF0RC_1LG---_1LB1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_63 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1LE0LF_1LA1RC_0LC1RC_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LA_1RE0RF_1RA1LC_0RC1LC_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_64 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RE_0LE0LC_1RA0LF_1LE0LC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LE_0RE0RC_1LA0RF_1RE0RC_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_65 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LF_1RE0LF_1RC1RD_1RB1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RF_1LE0RF_1LC1LD_1LB1RC_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_66 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD0RG_1LE0RF_1RF0LD_0LC0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD0LG_1RE0LF_1LF0RD_0RC0LA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_67 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RF_1LE---_0LF0LG_1LG0RB_1RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LF_1RE---_0RF0RG_1RG0LB_1LB1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_68 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD0LD_1LA0LF_0RA1LC_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD0RD_1RA0RF_0LA1RC_0LA0LG_1LF---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_69 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD0RG_1LA0LC_0LD0LE_0RA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD0LG_1RA0RC_0RD0RE_0LA1LF_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_70 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0LD_1LA1LG_0RA1LC_1RB---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0RD_1RA1RG_0LA1RC_1LB---_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_71 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0LC_1LA1LC_1RF0RE_1LD1RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0RC_1RA1RC_1LF0LE_1RD1LD_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_72 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_0LA1LF_0LD---_0LG0LC_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0LA_0RA1RF_0RD---_0RG0RC_0RC0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_73 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RA_0LA1LF_0LD---_0LG0RD_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0LA_0RA1RF_0RD---_0RG0LD_0RC0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_74 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LA0LD_1RE1LC_1RF0LC_0LF1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RB0RC_1RA0RD_1LE1RC_1LF0RC_0RF1LG_0LA---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_75 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LA0LD_1RE1LC_1RF0LC_0RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RB0RC_1RA0RD_1LE1RC_1LF0RC_0LA1LG_0LA---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_76 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LG_0RA---_1RF0RD_1RB0LB_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RG_0LA---_1LF0LD_1LB0RB_0RC0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_77 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LB_0LE0LG_0RF0LG_1RA---_0LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RB_0RE0RG_0LF0RG_1LA---_0RC0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_78 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RB1LD_0RG0LE_0LF1RG_1RF0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RB1LC_1LB1RD_0LG0RE_0RF1LG_1LF0RD_0LA---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_79 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE0RF_1LF0LA_1RG0RC_1RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE0LF_1RF0RA_1LG0LC_1LD1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_80 : ~halts (TM_from_str "1RB1RE_1LC---_0RG0LD_1LE0LA_1LF1RC_0RA0RE_1RF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC---_0LG0RD_1RE0RA_1RF1LC_0LA0LE_1LF1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_81 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD1LB_0RA0LF_---1RC_1RD0RG_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RB_1RD1RB_0LA0RF_---1LC_1LD0LG_1LF0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_82 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE1LD_1LB1LF_---1RF_0RA1LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE1RD_1RB1RF_---1LF_0LA1RG_1LB0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_83 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0LE0RE_1LF0RA_1RG0RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0RE0LE_1RF0LA_1LG0LE_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_84 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0LE1LE_1LF0RA_1RG0RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0RE1RE_1RF0LA_1LG0LE_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_85 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0RA_1RA1RF_---1RG_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0LA_1LA1LF_---1LG_0RD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_86 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0RA_1RA1RF_---1RG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0LA_1LA1LF_---1LG_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_069_87 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LE0RD_0RB1RD_1RG0LF_1LA1LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RE0LD_0LB1LD_1LG0RF_1RA1RF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_069_88 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA0LD_1LE0RF_1RA0LB_1RD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RC_1LA0RD_1RE0LF_1LA0RB_1LD0LG_0LA---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_89 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_---1LE_1RA0RG_0RA0RE_1LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_---1RE_1LA0LG_0LA0LE_1RG0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_90 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RE0LD_1RE0LC_0LB0LD_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LE0RD_1LE0RC_0RB0RD_1LF0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_91 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_---1LA_0RA1RE_1LB0RG_1RF1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_---1RA_0LA1LE_1RB0LG_1LF1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_92 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_---1LE_0RA1RE_1LB0RG_1RF1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_---1RE_0LA1LE_1RB0LG_1LF1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_069_93 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_---1RE_0RA1RE_1LB0RG_1RF1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_---1LE_0LA1LE_1RB0LG_1LF1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_94 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_---1RE_1RA0RG_0RA0RE_1LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_---1LE_1LA0LG_0LA0LE_1RG0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_95 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_0LA1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_0RA1LE_0LD0LB_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_96 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_0LB1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_0RB1LE_0LD0LB_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_97 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_0LC1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_0RC1LE_0LD0LB_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_98 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_1LA1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_1RA1LE_0LD0LB_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_069_99 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_1RF1RE_0RD0RB_0RA0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_1LF1LE_0LD0LB_0LA0LG_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
