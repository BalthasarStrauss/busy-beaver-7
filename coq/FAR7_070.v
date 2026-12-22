(* FAR7_070.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 70/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (59%uint63, 31%uint63); (61%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (53%uint63, 30%uint63); (55%uint63, 30%uint63); (55%uint63, 30%uint63); (12%uint63, 11%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (48%uint63, 3%uint63); (12%uint63, 43%uint63); (48%uint63, 3%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (49%uint63, 3%uint63); (12%uint63, 46%uint63); (50%uint63, 3%uint63); (12%uint63, 47%uint63); (51%uint63, 3%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 25%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 27%uint63); (12%uint63, 30%uint63); (3%uint63, 13%uint63); (16%uint63, 30%uint63); (17%uint63, 30%uint63); (18%uint63, 30%uint63); (4%uint63, 13%uint63); (5%uint63, 13%uint63); (6%uint63, 13%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (7%uint63, 13%uint63); (8%uint63, 13%uint63); (9%uint63, 13%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (10%uint63, 13%uint63); (10%uint63, 13%uint63); (51%uint63, 31%uint63); (52%uint63, 32%uint63); (53%uint63, 33%uint63); (54%uint63, 34%uint63); (59%uint63, 35%uint63); (60%uint63, 36%uint63); (62%uint63, 37%uint63); (62%uint63, 38%uint63); (62%uint63, 38%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 61%uint63); (2%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 27%uint63); (2%uint63, 21%uint63); (2%uint63, 21%uint63); (39%uint63, 13%uint63); (40%uint63, 13%uint63); (41%uint63, 13%uint63); (43%uint63, 13%uint63); (56%uint63, 30%uint63); (42%uint63, 13%uint63); (58%uint63, 30%uint63); (45%uint63, 13%uint63); (44%uint63, 13%uint63); (46%uint63, 13%uint63); (58%uint63, 30%uint63); (47%uint63, 13%uint63); (58%uint63, 30%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (21%uint63, 30%uint63); (3%uint63, 6%uint63); (3%uint63, 7%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (3%uint63, 8%uint63); (27%uint63, 30%uint63); (3%uint63, 9%uint63); (3%uint63, 11%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (3%uint63, 19%uint63); (4%uint63, 5%uint63); (10%uint63, 5%uint63); (12%uint63, 5%uint63); (13%uint63, 5%uint63); (14%uint63, 5%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (20%uint63, 5%uint63); (20%uint63, 5%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (3%uint63, 54%uint63); (3%uint63, 55%uint63); (3%uint63, 56%uint63); (3%uint63, 57%uint63); (3%uint63, 58%uint63); (3%uint63, 59%uint63); (3%uint63, 59%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (3%uint63, 46%uint63); (3%uint63, 47%uint63); (3%uint63, 48%uint63); (3%uint63, 19%uint63); (3%uint63, 48%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (39%uint63, 5%uint63); (40%uint63, 5%uint63); (41%uint63, 5%uint63); (42%uint63, 5%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 25%uint63); (2%uint63, 27%uint63); (2%uint63, 28%uint63); (2%uint63, 28%uint63); (12%uint63, 30%uint63); (3%uint63, 13%uint63); (16%uint63, 30%uint63); (17%uint63, 30%uint63); (18%uint63, 30%uint63); (4%uint63, 13%uint63); (5%uint63, 13%uint63); (6%uint63, 13%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (7%uint63, 13%uint63); (8%uint63, 13%uint63); (9%uint63, 13%uint63); (26%uint63, 30%uint63); (10%uint63, 13%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (10%uint63, 13%uint63); (54%uint63, 31%uint63); (55%uint63, 32%uint63); (56%uint63, 33%uint63); (57%uint63, 34%uint63); (58%uint63, 35%uint63); (60%uint63, 36%uint63); (62%uint63, 37%uint63); (62%uint63, 38%uint63); (62%uint63, 38%uint63); (2%uint63, 28%uint63); (2%uint63, 59%uint63); (2%uint63, 51%uint63); (2%uint63, 61%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 53%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (40%uint63, 13%uint63); (42%uint63, 13%uint63); (46%uint63, 13%uint63); (47%uint63, 13%uint63); (48%uint63, 13%uint63); (18%uint63, 30%uint63); (49%uint63, 13%uint63); (18%uint63, 30%uint63); (50%uint63, 13%uint63); (18%uint63, 30%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (16%uint63, 38%uint63); (4%uint63, 8%uint63); (4%uint63, 10%uint63); (4%uint63, 12%uint63); (43%uint63, 13%uint63); (5%uint63, 7%uint63); (44%uint63, 14%uint63); (5%uint63, 9%uint63); (49%uint63, 15%uint63); (5%uint63, 11%uint63); (20%uint63, 41%uint63); (21%uint63, 42%uint63); (22%uint63, 59%uint63); (4%uint63, 18%uint63); (50%uint63, 19%uint63); (5%uint63, 17%uint63); (32%uint63, 61%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (55%uint63, 29%uint63); (56%uint63, 30%uint63); (56%uint63, 31%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (35%uint63, 61%uint63); (36%uint63, 61%uint63); (36%uint63, 61%uint63); (4%uint63, 34%uint63); (56%uint63, 31%uint63); (5%uint63, 33%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 33%uint63); (47%uint63, 39%uint63); (48%uint63, 40%uint63); (58%uint63, 40%uint63); (47%uint63, 52%uint63); (47%uint63, 54%uint63); (4%uint63, 51%uint63); (4%uint63, 53%uint63); (5%uint63, 17%uint63); (5%uint63, 17%uint63); (4%uint63, 45%uint63); (4%uint63, 46%uint63); (4%uint63, 53%uint63); (4%uint63, 53%uint63); (5%uint63, 11%uint63); (48%uint63, 40%uint63); (5%uint63, 11%uint63); (48%uint63, 40%uint63); (4%uint63, 53%uint63); (4%uint63, 53%uint63); (5%uint63, 17%uint63); (4%uint63, 57%uint63); (47%uint63, 54%uint63); (32%uint63, 61%uint63); (47%uint63, 54%uint63); (4%uint63, 28%uint63); (4%uint63, 28%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 30%uint63); (21%uint63, 3%uint63); (13%uint63, 31%uint63); (14%uint63, 32%uint63); (15%uint63, 33%uint63); (16%uint63, 34%uint63); (17%uint63, 35%uint63); (18%uint63, 36%uint63); (19%uint63, 37%uint63); (20%uint63, 38%uint63); (20%uint63, 38%uint63); (22%uint63, 3%uint63); (23%uint63, 3%uint63); (24%uint63, 3%uint63); (25%uint63, 3%uint63); (26%uint63, 3%uint63); (27%uint63, 3%uint63); (28%uint63, 3%uint63); (29%uint63, 3%uint63); (29%uint63, 3%uint63); (21%uint63, 4%uint63); (21%uint63, 5%uint63); (21%uint63, 6%uint63); (21%uint63, 7%uint63); (21%uint63, 8%uint63); (21%uint63, 9%uint63); (21%uint63, 10%uint63); (21%uint63, 11%uint63); (21%uint63, 11%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (58%uint63, 40%uint63); (61%uint63, 41%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (63%uint63, 45%uint63); (63%uint63, 46%uint63); (63%uint63, 46%uint63); (57%uint63, 33%uint63); (18%uint63, 36%uint63); (59%uint63, 33%uint63); (60%uint63, 33%uint63); (18%uint63, 36%uint63); (62%uint63, 33%uint63); (18%uint63, 36%uint63); (62%uint63, 33%uint63); (62%uint63, 33%uint63); (22%uint63, 3%uint63); (25%uint63, 3%uint63); (22%uint63, 3%uint63); (25%uint63, 3%uint63); (25%uint63, 3%uint63); (22%uint63, 3%uint63); (25%uint63, 3%uint63); (22%uint63, 3%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (31%uint63, 3%uint63); (32%uint63, 4%uint63); (33%uint63, 9%uint63); (10%uint63, 29%uint63); (11%uint63, 30%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (34%uint63, 14%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (17%uint63, 60%uint63); (18%uint63, 61%uint63); (34%uint63, 15%uint63); (34%uint63, 16%uint63); (34%uint63, 45%uint63); (7%uint63, 19%uint63); (7%uint63, 20%uint63); (48%uint63, 61%uint63); (49%uint63, 61%uint63); (37%uint63, 30%uint63); (38%uint63, 30%uint63); (39%uint63, 30%uint63); (41%uint63, 30%uint63); (33%uint63, 27%uint63); (33%uint63, 28%uint63); (52%uint63, 14%uint63); (53%uint63, 14%uint63); (31%uint63, 35%uint63); (31%uint63, 36%uint63); (7%uint63, 21%uint63); (7%uint63, 22%uint63); (7%uint63, 23%uint63); (7%uint63, 24%uint63); (32%uint63, 25%uint63); (32%uint63, 26%uint63); (7%uint63, 40%uint63); (7%uint63, 42%uint63); (7%uint63, 43%uint63); (18%uint63, 61%uint63); (7%uint63, 44%uint63); (18%uint63, 61%uint63); (18%uint63, 61%uint63); (18%uint63, 61%uint63); (34%uint63, 45%uint63); (58%uint63, 30%uint63); (59%uint63, 30%uint63); (7%uint63, 50%uint63); (7%uint63, 51%uint63); (49%uint63, 61%uint63); (49%uint63, 61%uint63); (7%uint63, 46%uint63); (7%uint63, 47%uint63); (33%uint63, 56%uint63); (33%uint63, 57%uint63); (53%uint63, 14%uint63); (53%uint63, 14%uint63); (7%uint63, 44%uint63); (7%uint63, 44%uint63); (31%uint63, 62%uint63); (31%uint63, 63%uint63); (32%uint63, 54%uint63); (32%uint63, 55%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (29%uint63, 7%uint63); (44%uint63, 8%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (12%uint63, 28%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (11%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 42%uint63); (14%uint63, 43%uint63); (12%uint63, 41%uint63); (15%uint63, 48%uint63); (15%uint63, 49%uint63); (15%uint63, 50%uint63); (15%uint63, 51%uint63); (13%uint63, 54%uint63); (15%uint63, 52%uint63); (15%uint63, 52%uint63); (11%uint63, 60%uint63); (44%uint63, 57%uint63); (44%uint63, 58%uint63); (44%uint63, 58%uint63); (16%uint63, 53%uint63); (16%uint63, 55%uint63); (16%uint63, 56%uint63); (16%uint63, 59%uint63); (16%uint63, 59%uint63); (29%uint63, 45%uint63); (14%uint63, 43%uint63); (29%uint63, 46%uint63); (29%uint63, 47%uint63); (61%uint63, 9%uint63); (61%uint63, 9%uint63); (29%uint63, 47%uint63); (12%uint63, 62%uint63); (11%uint63, 60%uint63); (13%uint63, 54%uint63); (12%uint63, 28%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 3%uint63); (12%uint63, 14%uint63); (15%uint63, 4%uint63); (16%uint63, 5%uint63); (17%uint63, 6%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (20%uint63, 9%uint63); (21%uint63, 10%uint63); (22%uint63, 11%uint63); (22%uint63, 11%uint63); (23%uint63, 28%uint63); (24%uint63, 25%uint63); (13%uint63, 3%uint63); (26%uint63, 29%uint63); (27%uint63, 30%uint63); (31%uint63, 36%uint63); (32%uint63, 37%uint63); (33%uint63, 38%uint63); (34%uint63, 40%uint63); (35%uint63, 41%uint63); (35%uint63, 41%uint63); (53%uint63, 47%uint63); (39%uint63, 49%uint63); (13%uint63, 3%uint63); (42%uint63, 51%uint63); (43%uint63, 52%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (44%uint63, 59%uint63); (45%uint63, 60%uint63); (46%uint63, 62%uint63); (48%uint63, 63%uint63); (48%uint63, 63%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (53%uint63, 50%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (53%uint63, 54%uint63); (53%uint63, 55%uint63); (53%uint63, 56%uint63); (53%uint63, 57%uint63); (53%uint63, 58%uint63); (13%uint63, 3%uint63); (53%uint63, 58%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (53%uint63, 47%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (27%uint63, 30%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 45%uint63); (2%uint63, 48%uint63); (19%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (55%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 28%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 28%uint63); (7%uint63, 28%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 28%uint63); (9%uint63, 28%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 28%uint63); (13%uint63, 28%uint63); (19%uint63, 28%uint63); (20%uint63, 28%uint63); (20%uint63, 28%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (46%uint63, 28%uint63); (48%uint63, 28%uint63); (50%uint63, 28%uint63); (51%uint63, 28%uint63); (52%uint63, 28%uint63); (53%uint63, 28%uint63); (53%uint63, 28%uint63); (55%uint63, 29%uint63); (56%uint63, 30%uint63); (57%uint63, 31%uint63); (58%uint63, 32%uint63); (59%uint63, 33%uint63); (60%uint63, 34%uint63); (61%uint63, 35%uint63); (62%uint63, 36%uint63); (62%uint63, 36%uint63); (2%uint63, 44%uint63); (2%uint63, 15%uint63); (2%uint63, 44%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (38%uint63, 28%uint63); (20%uint63, 28%uint63); (40%uint63, 28%uint63); (2%uint63, 43%uint63); (41%uint63, 28%uint63); (2%uint63, 45%uint63); (42%uint63, 28%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (42%uint63, 28%uint63); (2%uint63, 21%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (2%uint63, 25%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 27%uint63); (58%uint63, 32%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (43%uint63, 26%uint63); (45%uint63, 27%uint63); (47%uint63, 28%uint63); (49%uint63, 29%uint63); (49%uint63, 29%uint63); (2%uint63, 32%uint63); (2%uint63, 35%uint63); (51%uint63, 21%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 53%uint63); (19%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 54%uint63); (2%uint63, 60%uint63); (2%uint63, 59%uint63); (2%uint63, 62%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 38%uint63); (2%uint63, 63%uint63); (42%uint63, 21%uint63); (30%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (31%uint63, 21%uint63); (50%uint63, 21%uint63); (33%uint63, 21%uint63); (52%uint63, 21%uint63); (34%uint63, 21%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (20%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (6%uint63, 12%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (14%uint63, 31%uint63); (3%uint63, 11%uint63); (17%uint63, 32%uint63); (19%uint63, 33%uint63); (4%uint63, 5%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (34%uint63, 35%uint63); (25%uint63, 36%uint63); (3%uint63, 21%uint63); (28%uint63, 37%uint63); (29%uint63, 38%uint63); (3%uint63, 22%uint63); (30%uint63, 39%uint63); (3%uint63, 23%uint63); (30%uint63, 39%uint63); (4%uint63, 13%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 18%uint63); (3%uint63, 24%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (3%uint63, 26%uint63); (3%uint63, 27%uint63); (3%uint63, 27%uint63); (58%uint63, 46%uint63); (59%uint63, 47%uint63); (60%uint63, 49%uint63); (3%uint63, 48%uint63); (45%uint63, 35%uint63); (61%uint63, 49%uint63); (62%uint63, 49%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (19%uint63, 33%uint63); (19%uint63, 33%uint63); (19%uint63, 33%uint63); (19%uint63, 33%uint63); (19%uint63, 33%uint63); (3%uint63, 52%uint63); (45%uint63, 35%uint63); (45%uint63, 35%uint63); (4%uint63, 40%uint63); (45%uint63, 35%uint63); (45%uint63, 35%uint63); (45%uint63, 35%uint63); (4%uint63, 41%uint63); (45%uint63, 35%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 44%uint63); (4%uint63, 44%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (20%uint63, 3%uint63); (21%uint63, 4%uint63); (27%uint63, 5%uint63); (28%uint63, 6%uint63); (39%uint63, 7%uint63); (40%uint63, 8%uint63); (50%uint63, 9%uint63); (51%uint63, 10%uint63); (51%uint63, 10%uint63); (56%uint63, 23%uint63); (12%uint63, 11%uint63); (12%uint63, 14%uint63); (58%uint63, 36%uint63); (21%uint63, 22%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (12%uint63, 29%uint63); (12%uint63, 31%uint63); (27%uint63, 26%uint63); (20%uint63, 15%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (28%uint63, 35%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (60%uint63, 36%uint63); (50%uint63, 42%uint63); (62%uint63, 36%uint63); (40%uint63, 30%uint63); (62%uint63, 36%uint63); (62%uint63, 36%uint63); (39%uint63, 32%uint63); (20%uint63, 46%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (12%uint63, 49%uint63); (12%uint63, 52%uint63); (58%uint63, 36%uint63); (51%uint63, 10%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (21%uint63, 53%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (62%uint63, 36%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (62%uint63, 36%uint63); (27%uint63, 26%uint63); (50%uint63, 42%uint63); (21%uint63, 22%uint63); (12%uint63, 41%uint63); (21%uint63, 22%uint63); (12%uint63, 43%uint63); (21%uint63, 22%uint63); (12%uint63, 44%uint63); (21%uint63, 22%uint63); (12%uint63, 45%uint63); (62%uint63, 36%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_070_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_1RF1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_1LF1LE_0LD0LB_0LA0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_01 : ~halts (TM_from_str "1RB1RE_1LC0LG_---0LD_1RE1LF_1RA0RD_1RG0LE_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RG_---0RD_1LE1RF_1LA0LD_1LG0RE_0RB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_02 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LB_1RF1RE_0RD0RB_0RA---_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RB_1LF1LE_0LD0LB_0LA---_0LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LB_1RE0LG_1LF---_0RG1RF_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD0RB_1LE0RG_1RF---_0LG1LF_1LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LE0LC_1RF1LF_1RG0RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1RE0RC_1LF1RF_1LG0LA_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA0LA_0LD0RF_1RG0RF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LA0RA_0RD0LF_1LG0LF_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA0LA_0LD1RF_0RG0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LA0RA_0RD1LF_0LG0LD_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA0LA_0LD1RF_1RC0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LA0RA_0RD1LF_1LC0LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA0LA_0LD1RF_1RC0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LA0RA_0RD1LF_1LC0LG_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA0LA_0LD1RF_1RG0RD_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LA0RA_0RD1LF_1LG0LD_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB0RE_1RD0LF_1LG---_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LB0LE_1LD0RF_1RG---_0RC1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_1RA0LA_0LB0RF_0RG---_1RD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_1LA0RA_0RB0LF_0LG---_1LD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_1RA0LA_0LB0RF_0RG---_1RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_1LA0RA_0RB0LF_0LG---_1LD1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_1RA0LB_0RF1RF_1RD1LG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_1LA0RB_0LF1LF_1LD1RG_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_1RA0LB_0RF1RG_1RD1LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_1LA0RB_0LF1LG_1LD1RA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LE1LD_1RA0LB_1LF0LD_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RE1RD_1LA0RB_1RF0RD_1LG0LF_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_16 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_0LB0LG_0RF1RA_1LC---_1LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_0RB0RG_0LF1LA_1RC---_1RB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_17 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_0LB0LG_0RF1RA_1RE---_1LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_0RB0RG_0LF1LA_1LE---_1RB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_070_18 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RG1RE_1RF0LG_---1RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LG1LE_1LF0RG_---1LA_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RG1RE_1RF0LG_0RA1RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LG1LE_1LF0RG_0LA1LA_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_20 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RG1RE_1RF1LC_---1RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LG1LE_1LF1RC_---1LA_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RG1RE_1RF1LC_0RA1RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LG1LE_1LF1RC_0LA1LA_---0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LF1LA_---0LA_1LG0LF_0LE1LC_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RF1RA_---0RA_1RG0RF_0RE1RC_1LA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_23 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD1LB_1RE0LC_0RF1RD_0LB1RG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD1RB_1LE0RC_0LF1LD_0RB1LG_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_0LB1LF_1RA0RG_0LD0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_0RB1RF_1LA0LG_0RD0LE_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_25 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1RE0LF_1RC1LG_1LC0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_1LE0RF_1LC1RG_1RC0RB_0RF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_26 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE0LD_1LC1LF_1RF0RG_1RA0LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE0RD_1RC1RF_1LF0LG_1LA0RC_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_27 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LF0LD_1LE0LB_0RA1LC_1RA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RF0RD_1RE0RB_0LA1RC_1LA1LG_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_28 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LB0LD_0LC1RD_---1RG_1RE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RB0RD_0RC1LD_---1LG_1LE1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_29 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LB_0RD0RG_1RB1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0RB_0LD0LG_1LB1RA_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_30 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LB_0RD0RG_1RB1LF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0RB_0LD0LG_1LB1RF_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_31 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LF1LD_0LE1LB_1RA0RE_0RG0LC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RF1RD_0RE1RB_1LA0LE_0LG0RC_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_32 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0RC1LF_1RF0RG_0LC0LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0LC1RF_1LF0LG_0RC0RA_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_33 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0RC1LF_1RF0RG_0LC0LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0LC1RF_1LF0LG_0RC0RA_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_34 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0RC1LF_1RF0RG_0LC0LA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0LC1RF_1LF0LG_0RC0RA_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_35 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0RC1LF_1RF0RG_0LC0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0LC1RF_1LF0LG_0RC0RA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_36 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB0LD_---0RA_0RA1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RB0RD_---0LA_0LA1LG_0LF0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_37 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD1LD_1RA0LF_---0RF_1LG1LB_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD1RD_1LA0RF_---0LF_1RG1RB_1LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_38 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RC0LD_1LE1LB_1RF1RB_---1RA_0LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_0LC0RD_1RE1RB_1LF1LB_---1LA_0RA0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_39 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LC_1RA1RF_1RD0RA_1RE0LF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD1RC_1LA1LF_1LD0LA_1LE0RF_---0LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_40 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB1LC_1RA0RF_1RA0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RB1RC_1LA0LF_1LA0RC_1LF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_41 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_1LC1RG_0RF0LG_---1LA_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_1RC1LG_0LF0RG_---1RA_1RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_42 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_1LC1RG_1RF0LG_---0RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_1RC1LG_1LF0RG_---0LG_1RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_43 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RF0LD_1LE0RF_0LC0LB_1RD1RC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LF0RD_1RE0LF_0RC0RB_1LD1LC_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_44 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_1RA0RA_0RB0RF_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_1LA0LA_0LB0LF_1LG0RC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_45 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB1LB_0LF0RA_1LG1RF_0RE0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB1RB_0RF0LA_1RG1LF_0LE0RC_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_46 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD0LB_1RA1LC_1RG0RF_0LD1RB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD0RB_1LA1RC_1LG0LF_0RD1LB_---0LE") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_47 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LF0RD_0RG0RE_1RC0LF_1RA1LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RF0LD_0LG0LE_1LC0RF_1LA1RB_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_48 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_0LB1LF_1RC0RG_0LD0LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_0RB1RF_1LC0LG_0RD0RC_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_49 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_0RE1LG_0LF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_50 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_0LE1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_0RE1LG_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_51 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_1RD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_1LD1LG_0LF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_52 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_1RD1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_1LD1LG_1RA---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_53 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD0LC_1LB0RG_0LF1LD_0RD1RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD0RC_1RB0LG_0RF1RD_0LD1LA_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_54 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_0LB0RD_0RC0RG_1LD1LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LA0RD_0RB0LD_0LC0LG_1RD1RC_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_55 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE0LD_0RB0RE_1RF0LC_1RD0RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RE0RD_0LB0LE_1LF0RC_1LD0LA_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_56 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_0LB1LF_1RC---_0LD0LC_1RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_0RB1RF_1LC---_0RD0RC_1LC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_57 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RD0LB_1RG1LA_0LC1RF_0RD---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LD0RB_1LG1RA_0RC1LF_0LD---_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_58 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0LD_1LE1LC_1LF0RA_1RG0LA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE0RD_1RE1RC_1RF0LA_1LG0RA_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_59 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD1LB_1LE0LD_0RF0RF_0RA1RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD1RB_1RE0RD_0LF0LF_0LA1LF_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_60 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_1LB0RD_---0RF_0RG1RD_0RC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1LG_0LA0RD_1RB0LD_---0LF_0LG1LD_0LC0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_61 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF1LD_1RA0RF_1RD0RD_0LE0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF1RD_1LA0LF_1LD0LD_0RE0RC_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_070_62 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1LE0LB_1RF0RA_0RC0RF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1RC1LG_1LA0RD_1RE0RB_1LF0LA_0LC0LF_0RC---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_63 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD1RG_1LB1LE_1LD1LF_0RD0RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD1LG_1RB1RE_1RD1RF_0LD0LA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_64 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LB1LD_1RA0RF_1RA---_1RD1LG_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RC_1RB1RD_1LA0LF_1LA---_1LD1RG_0RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_65 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RA_1LB1LD_1RG1RF_1LB0LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LA_1RB1RD_1LG1LF_1RB0RD_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_66 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RF_0LE1LB_0LB0RG_0LE0RA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LF_0RE1RB_0RB0LG_0RE0LA_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_67 : ~halts (TM_from_str "1RB1RE_1RC0LC_1RD1LE_0LB---_1RA0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RC_1LD1RE_0RB---_1LA0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_070_68 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RF_0LG0LE_1RA1LD_1RG---_0LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB0LF_0RG0RE_1LA1RD_1LG---_0RE0LE") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_69 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RE_0RG0LA_1LF0RF_0RD0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LE_0LG0RA_1RF0LF_0LD0RB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_70 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RE_1LB1LA_0LF0LD_1RC0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1LE_1RB1RA_0RF0RD_1LC0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_71 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RD_1RG0RA_0LB1LG_0LC---_1LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LD_1LG0LA_0RB1RG_0RC---_1RB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_72 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RG_1LE0LD_0LF0RF_---1LG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD0LG_1RE0RD_0RF0LF_---1RG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_73 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RG_1LE0LF_0LF---_1LB1LG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD0LG_1RE0RF_0RF---_1RB1RG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_74 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RG_1LE0LF_0LF0LB_1LB1LE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD0LG_1RE0RF_0RF0RB_1RB1RE_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_75 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1RB_1LE0LD_0LF0RF_---1LG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD1LB_1RE0RD_0RF0LF_---1RG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_76 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1RB_1LE0LF_0LF---_1LB1LG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD1LB_1RE0RF_0RF---_1RB1RG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_77 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1RB_1LE0LF_0LF---_1LB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD1LB_1RE0RF_0RF---_1RB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_78 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1RG_1LE0LF_0LF0LB_1LB1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD1LG_1RE0RF_0RF0RB_1RB1RE_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_79 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RG_0RB1LD_1RA0LF_1LB1LE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LG_0LB1RD_1LA0RF_1RB1RE_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_80 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RD_1LA1LE_0RG1LF_0LC1LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD0LD_1RA1RE_0LG1RF_0RC1RD_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_81 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD0RF_1LB0LE_1LD0LE_1RA1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LC_0RD0LF_1RB0RE_1RD0RE_1LA1LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_82 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD0RF_1LB0LE_1LD1RC_1RA1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LC_0RD0LF_1RB0RE_1RD1LC_1LA1LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_83 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD0RE_1LB0LD_1RF1LC_0LE0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD0LE_1RB0RD_1LF1RC_0RE0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_84 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0LG_0RB0RE_1RA1LF_0LC---_0RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD0RG_0LB0LE_1LA1RF_0RC---_0LD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_85 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RG_0LF0LE_1LF0RA_1LA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD0LG_0RF0RE_1RF0LA_1RA0RC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_86 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD0RG_1LE1LD_1RF0RB_1RA0LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD0LG_1RE1RD_1LF0LB_1LA0RF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_87 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RA_1LE1LD_1LF0RE_0LA0RG_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LA_1RE1RD_1RF0LE_0RA0LG_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_88 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RG_1LE1LD_1RF0RB_1RA0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LG_1RE1RD_1LF0LB_1LA0RF_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_89 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RG_1LE1LD_1RF0RB_1RA0LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LG_1RE1RD_1LF0LB_1LA0RF_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_90 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RD_1RA0LA_1LF---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LG_0RD1LD_1LA0RA_1RF---_0LA0RG_0RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_91 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RB_1LE0LD_1RF0LC_---0RA_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0LB_1RE0RD_1LF0RC_---0LA_1LB0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_92 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1LA_0LA1LA_0RF0LF_---1LC_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD1RA_0RA1RA_0LF0RF_---1RC_0LA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_070_93 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RG_0LA---_1LF0RE_1RA1LG_1LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1LG_0RA---_1RF0LE_1LA1RG_1RE0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_94 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0RA_0RG1LE_1RA0LF_1RD1LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0LA_0LG1RE_1LA0RF_1LD1RF_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_95 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0LE_0LF0LC_1RD0RG_1RG1LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0RE_0RF0RC_1LD0LG_1LG1RC_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_96 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD1RG_1LB0RA_0RC1RF_---0LB_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD1LG_1RB0LA_0LC1LF_---0RB_0RD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_97 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD1RG_1LB0RA_0RC1RF_---0LG_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD1LG_1RB0LA_0LC1LF_---0RG_0RD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_070_98 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD0RA_1LB0LE_1RG0RF_1RD0LC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RD_0RD0LA_1RB0RE_1LG0LF_1LD0RC_1RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_070_99 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LE_---1RE_1RA0LF_1RG1LB_0RG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RE_---1LE_1LA0RF_1LG1RB_0LG1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
