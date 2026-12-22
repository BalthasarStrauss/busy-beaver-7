(* FAR7_033.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 33/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (28%uint63, 13%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (10%uint63, 22%uint63); (28%uint63, 13%uint63); (10%uint63, 23%uint63); (10%uint63, 41%uint63); (10%uint63, 42%uint63); (10%uint63, 43%uint63); (10%uint63, 47%uint63); (10%uint63, 47%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (11%uint63, 31%uint63); (11%uint63, 32%uint63); (58%uint63, 33%uint63); (59%uint63, 34%uint63); (60%uint63, 35%uint63); (61%uint63, 36%uint63); (10%uint63, 47%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (15%uint63, 37%uint63); (15%uint63, 38%uint63); (15%uint63, 39%uint63); (15%uint63, 40%uint63); (16%uint63, 48%uint63); (16%uint63, 50%uint63); (16%uint63, 52%uint63); (16%uint63, 54%uint63); (11%uint63, 32%uint63); (11%uint63, 32%uint63); (11%uint63, 32%uint63); (61%uint63, 56%uint63); (61%uint63, 57%uint63); (61%uint63, 57%uint63); (11%uint63, 32%uint63); (17%uint63, 7%uint63); (12%uint63, 44%uint63); (17%uint63, 7%uint63); (12%uint63, 45%uint63); (17%uint63, 7%uint63); (12%uint63, 46%uint63); (17%uint63, 7%uint63); (12%uint63, 46%uint63); (15%uint63, 40%uint63); (15%uint63, 40%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (61%uint63, 36%uint63); (61%uint63, 36%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (6%uint63, 5%uint63); (21%uint63, 7%uint63); (2%uint63, 3%uint63); (22%uint63, 9%uint63); (4%uint63, 3%uint63); (20%uint63, 23%uint63); (8%uint63, 3%uint63); (47%uint63, 11%uint63); (10%uint63, 3%uint63); (59%uint63, 12%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (59%uint63, 15%uint63); (59%uint63, 16%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (59%uint63, 24%uint63); (59%uint63, 25%uint63); (27%uint63, 33%uint63); (44%uint63, 31%uint63); (28%uint63, 41%uint63); (29%uint63, 43%uint63); (19%uint63, 3%uint63); (26%uint63, 3%uint63); (26%uint63, 3%uint63); (59%uint63, 25%uint63); (42%uint63, 48%uint63); (54%uint63, 37%uint63); (55%uint63, 38%uint63); (32%uint63, 33%uint63); (30%uint63, 3%uint63); (42%uint63, 49%uint63); (34%uint63, 3%uint63); (59%uint63, 53%uint63); (27%uint63, 51%uint63); (27%uint63, 52%uint63); (39%uint63, 3%uint63); (40%uint63, 3%uint63); (61%uint63, 33%uint63); (63%uint63, 33%uint63); (35%uint63, 3%uint63); (55%uint63, 62%uint63); (36%uint63, 3%uint63); (44%uint63, 31%uint63); (27%uint63, 52%uint63); (27%uint63, 52%uint63); (56%uint63, 43%uint63); (45%uint63, 3%uint63); (46%uint63, 3%uint63); (59%uint63, 16%uint63); (57%uint63, 3%uint63); (58%uint63, 3%uint63); (50%uint63, 3%uint63); (44%uint63, 31%uint63); (44%uint63, 31%uint63); (55%uint63, 38%uint63); (59%uint63, 53%uint63); (59%uint63, 53%uint63); (60%uint63, 43%uint63); (55%uint63, 38%uint63); (42%uint63, 49%uint63); (40%uint63, 3%uint63); (42%uint63, 49%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (11%uint63, 8%uint63); (14%uint63, 9%uint63); (26%uint63, 24%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (32%uint63, 53%uint63); (26%uint63, 28%uint63); (26%uint63, 29%uint63); (36%uint63, 54%uint63); (5%uint63, 15%uint63); (44%uint63, 55%uint63); (45%uint63, 56%uint63); (5%uint63, 16%uint63); (57%uint63, 38%uint63); (58%uint63, 39%uint63); (59%uint63, 40%uint63); (48%uint63, 60%uint63); (49%uint63, 61%uint63); (49%uint63, 61%uint63); (62%uint63, 46%uint63); (63%uint63, 51%uint63); (63%uint63, 52%uint63); (27%uint63, 24%uint63); (63%uint63, 52%uint63); (5%uint63, 7%uint63); (5%uint63, 10%uint63); (30%uint63, 24%uint63); (31%uint63, 24%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (5%uint63, 17%uint63); (41%uint63, 24%uint63); (42%uint63, 24%uint63); (43%uint63, 24%uint63); (5%uint63, 21%uint63); (50%uint63, 24%uint63); (26%uint63, 33%uint63); (26%uint63, 34%uint63); (26%uint63, 35%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (26%uint63, 37%uint63); (50%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 25%uint63); (5%uint63, 20%uint63); (26%uint63, 47%uint63); (26%uint63, 47%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (11%uint63, 8%uint63); (12%uint63, 9%uint63); (26%uint63, 22%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (30%uint63, 53%uint63); (26%uint63, 28%uint63); (26%uint63, 29%uint63); (33%uint63, 54%uint63); (5%uint63, 13%uint63); (5%uint63, 14%uint63); (57%uint63, 39%uint63); (58%uint63, 40%uint63); (59%uint63, 41%uint63); (37%uint63, 55%uint63); (38%uint63, 56%uint63); (60%uint63, 48%uint63); (46%uint63, 61%uint63); (47%uint63, 62%uint63); (47%uint63, 62%uint63); (27%uint63, 22%uint63); (63%uint63, 51%uint63); (63%uint63, 52%uint63); (63%uint63, 52%uint63); (5%uint63, 7%uint63); (5%uint63, 10%uint63); (31%uint63, 22%uint63); (32%uint63, 22%uint63); (5%uint63, 15%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (43%uint63, 22%uint63); (44%uint63, 22%uint63); (45%uint63, 22%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (26%uint63, 34%uint63); (26%uint63, 35%uint63); (26%uint63, 36%uint63); (50%uint63, 22%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (5%uint63, 25%uint63); (5%uint63, 25%uint63); (26%uint63, 42%uint63); (50%uint63, 22%uint63); (5%uint63, 21%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 14%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (32%uint63, 20%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (32%uint63, 34%uint63); (32%uint63, 35%uint63); (59%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 30%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (41%uint63, 53%uint63); (43%uint63, 54%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (33%uint63, 20%uint63); (48%uint63, 55%uint63); (49%uint63, 56%uint63); (32%uint63, 38%uint63); (32%uint63, 39%uint63); (32%uint63, 40%uint63); (32%uint63, 42%uint63); (51%uint63, 57%uint63); (52%uint63, 58%uint63); (52%uint63, 58%uint63); (32%uint63, 47%uint63); (32%uint63, 47%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (36%uint63, 20%uint63); (37%uint63, 20%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (44%uint63, 20%uint63); (45%uint63, 20%uint63); (46%uint63, 20%uint63); (5%uint63, 11%uint63); (50%uint63, 20%uint63); (5%uint63, 12%uint63); (5%uint63, 27%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (50%uint63, 20%uint63); (5%uint63, 13%uint63); (5%uint63, 14%uint63); (5%uint63, 29%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (32%uint63, 35%uint63); (32%uint63, 35%uint63); (32%uint63, 35%uint63); (32%uint63, 35%uint63); (32%uint63, 35%uint63); (32%uint63, 35%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (13%uint63, 9%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (38%uint63, 61%uint63); (44%uint63, 20%uint63); (45%uint63, 21%uint63); (46%uint63, 22%uint63); (5%uint63, 34%uint63); (47%uint63, 23%uint63); (50%uint63, 28%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (6%uint63, 32%uint63); (51%uint63, 24%uint63); (52%uint63, 25%uint63); (53%uint63, 26%uint63); (54%uint63, 27%uint63); (40%uint63, 62%uint63); (41%uint63, 63%uint63); (42%uint63, 63%uint63); (43%uint63, 63%uint63); (60%uint63, 33%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (7%uint63, 14%uint63); (43%uint63, 63%uint63); (6%uint63, 37%uint63); (60%uint63, 33%uint63); (50%uint63, 35%uint63); (7%uint63, 15%uint63); (5%uint63, 49%uint63); (50%uint63, 35%uint63); (5%uint63, 57%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (7%uint63, 36%uint63); (6%uint63, 48%uint63); (5%uint63, 19%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (5%uint63, 34%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (6%uint63, 56%uint63); (5%uint63, 34%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 5%uint63); (17%uint63, 10%uint63); (4%uint63, 54%uint63); (7%uint63, 16%uint63); (6%uint63, 55%uint63); (8%uint63, 18%uint63); (35%uint63, 11%uint63); (41%uint63, 14%uint63); (15%uint63, 40%uint63); (9%uint63, 62%uint63); (12%uint63, 62%uint63); (38%uint63, 47%uint63); (39%uint63, 48%uint63); (13%uint63, 62%uint63); (41%uint63, 37%uint63); (19%uint63, 55%uint63); (17%uint63, 10%uint63); (20%uint63, 55%uint63); (24%uint63, 18%uint63); (25%uint63, 18%uint63); (26%uint63, 18%uint63); (27%uint63, 18%uint63); (28%uint63, 18%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (41%uint63, 45%uint63); (41%uint63, 46%uint63); (36%uint63, 18%uint63); (36%uint63, 18%uint63); (39%uint63, 50%uint63); (39%uint63, 51%uint63); (39%uint63, 52%uint63); (39%uint63, 52%uint63); (17%uint63, 10%uint63); (41%uint63, 46%uint63); (49%uint63, 62%uint63); (41%uint63, 37%uint63); (41%uint63, 37%uint63); (21%uint63, 55%uint63); (17%uint63, 10%uint63); (31%uint63, 62%uint63); (32%uint63, 62%uint63); (33%uint63, 62%uint63); (34%uint63, 62%uint63); (34%uint63, 62%uint63); (22%uint63, 55%uint63); (23%uint63, 55%uint63); (39%uint63, 48%uint63); (29%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (41%uint63, 37%uint63); (57%uint63, 54%uint63); (60%uint63, 54%uint63); (35%uint63, 11%uint63); (56%uint63, 16%uint63); (35%uint63, 11%uint63); (35%uint63, 11%uint63); (58%uint63, 16%uint63); (59%uint63, 16%uint63); (61%uint63, 54%uint63); (41%uint63, 37%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 5%uint63); (3%uint63, 52%uint63); (7%uint63, 12%uint63); (26%uint63, 10%uint63); (6%uint63, 53%uint63); (8%uint63, 15%uint63); (41%uint63, 11%uint63); (45%uint63, 16%uint63); (22%uint63, 25%uint63); (9%uint63, 55%uint63); (13%uint63, 60%uint63); (17%uint63, 53%uint63); (44%uint63, 27%uint63); (46%uint63, 28%uint63); (18%uint63, 53%uint63); (14%uint63, 63%uint63); (29%uint63, 15%uint63); (30%uint63, 15%uint63); (31%uint63, 15%uint63); (32%uint63, 15%uint63); (33%uint63, 15%uint63); (45%uint63, 43%uint63); (42%uint63, 15%uint63); (42%uint63, 15%uint63); (19%uint63, 53%uint63); (26%uint63, 10%uint63); (20%uint63, 53%uint63); (21%uint63, 53%uint63); (45%uint63, 47%uint63); (45%uint63, 48%uint63); (45%uint63, 49%uint63); (45%uint63, 50%uint63); (45%uint63, 51%uint63); (23%uint63, 53%uint63); (24%uint63, 53%uint63); (24%uint63, 53%uint63); (46%uint63, 34%uint63); (46%uint63, 35%uint63); (46%uint63, 36%uint63); (46%uint63, 36%uint63); (26%uint63, 10%uint63); (45%uint63, 51%uint63); (54%uint63, 63%uint63); (45%uint63, 43%uint63); (26%uint63, 10%uint63); (45%uint63, 43%uint63); (37%uint63, 63%uint63); (38%uint63, 63%uint63); (39%uint63, 63%uint63); (40%uint63, 63%uint63); (40%uint63, 63%uint63); (56%uint63, 52%uint63); (57%uint63, 52%uint63); (46%uint63, 28%uint63); (58%uint63, 52%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (22%uint63, 25%uint63); (61%uint63, 52%uint63); (7%uint63, 12%uint63); (22%uint63, 25%uint63); (61%uint63, 52%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (13%uint63, 3%uint63); (12%uint63, 30%uint63); (15%uint63, 31%uint63); (16%uint63, 32%uint63); (17%uint63, 33%uint63); (21%uint63, 34%uint63); (22%uint63, 35%uint63); (23%uint63, 36%uint63); (27%uint63, 37%uint63); (28%uint63, 38%uint63); (28%uint63, 38%uint63); (14%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (24%uint63, 3%uint63); (25%uint63, 3%uint63); (26%uint63, 3%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (29%uint63, 3%uint63); (29%uint63, 3%uint63); (13%uint63, 11%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (57%uint63, 40%uint63); (58%uint63, 41%uint63); (59%uint63, 42%uint63); (60%uint63, 43%uint63); (61%uint63, 44%uint63); (62%uint63, 45%uint63); (63%uint63, 46%uint63); (63%uint63, 46%uint63); (17%uint63, 33%uint63); (17%uint63, 33%uint63); (17%uint63, 33%uint63); (23%uint63, 36%uint63); (17%uint63, 33%uint63); (23%uint63, 36%uint63); (14%uint63, 3%uint63); (23%uint63, 36%uint63); (17%uint63, 33%uint63); (17%uint63, 33%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63); (14%uint63, 3%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_033_00 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RE1LD_0LB1LC_0RA0LE_0LA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1RF_1LE1RD_0RB1RC_0LA0RE_0RA0LG_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_01 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RF0LD_1LE1LB_0LF0LE_0RA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1LA_1LF0RD_1RE1RB_0RF0RE_0LA1LG_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_02 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA1LD_0LE0LA_1LB0RG_0RB0RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA1RD_0RE0RA_1RB0LG_0LB0LE_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_03 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RD0LD_1LE1RG_1LA1LD_---0LA_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LD0RD_1RE1LG_1RA1RD_---0RA_0LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_04 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE0LD_1LC0RF_0RA1RD_0LB---_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE0RD_1RC0LF_0LA1LD_0RB---_1LE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_05 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RG_1RE0LA_1LF0RB_1LC0LE_0LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LG_1LE0RA_1RF0LB_1RC0RE_0RD0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_06 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LG_1LE1RA_1RB1LF_0RG0LC_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RG_1RE1LA_1LB1RF_0LG0RC_1LC0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_07 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_08 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LF_1RE1LD_1LC0RF_0LG0RA_0LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RF_1LE1RD_1RC0LF_0RG0LA_0RE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_09 : ~halts (TM_from_str "1RB0RC_0RC0LE_0LD1LD_1LE1RG_1RF1LB_0RG0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC0RE_0RD1RD_1RE1LG_1LF1RB_0LG0LA_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_10 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LD_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_11 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LF_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_12 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0RG_0LE---_0LF0LB_1LA0RD_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0LG_0RE---_0RF0RB_1RA0LD_1LB0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_13 : ~halts (TM_from_str "1RB0RC_0RC1LF_0LD1RD_1RE---_1LB1RF_1RA0LG_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC1RF_0RD1LD_1LE---_1RB1LF_1LA0RG_0RB1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_14 : ~halts (TM_from_str "1RB0RC_0RC1RE_1LD0RA_0LE0LD_1RF0LC_1RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC1LE_1RD0LA_0RE0RD_1LF0RC_1LA0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_15 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RG_0LE0LC_1LA1RC_1RA---_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LG_0RE0RC_1RA1LC_1LA---_0LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_16 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_1RE0LG_1LC0RF_1RD0RA_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA---_1RD0RC_1LE0RG_1RC0LF_1LD0LA_0RF1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_17 : ~halts (TM_from_str "1RB0RC_1LA---_1RD1LC_1LE0RE_1RF0LG_0LA1RA_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA---_1LD1RC_1RE0LE_1LF0RG_0RA1LA_0RD1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_18 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE1LG_0LF1LD_1RC1RD_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0RD_1RE1RG_0RF1RD_1LC1LD_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_19 : ~halts (TM_from_str "1RB0RC_1LA0LC_1RD1RC_1LE0RF_1LA0LD_1LD1RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA0RC_1LD1LC_1RE0LF_1RA0RD_1RD1LG_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_20 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RE0RD_1RC0LF_0RF1LD_1LB0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LE0LD_1LC0RF_0LF1RD_1RB0LG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_21 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA0LD_0LE0LA_1LC1LB_1LD1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA0LF_1LA0RD_0RE0RA_1RC1RB_1RD1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_22 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1RD_1RE0RE_1LF1LA_1RC0LE_1LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA0LG_---1LD_1LE0LE_1RF1RA_1LC0RE_1RG0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_23 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RE0LB_1RF1LC_---0RD_1RA0RG_0RF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1RD_1LE0RB_1LF1RC_---0LD_1LA0LG_0LF1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_24 : ~halts (TM_from_str "1RB0RC_1LA1RA_1LF1RD_0RE1LD_1LC0RF_1RG0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LA_1RF1LD_0LE1RD_1RC0LF_1LG0RE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_25 : ~halts (TM_from_str "1RB0RC_1LA1RA_1LF1RD_0RE1LD_1LC0RF_1RG0LE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LA_1RF1LD_0LE1RD_1RC0LF_1LG0RE_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_26 : ~halts (TM_from_str "1RB0RC_1LA1RD_0RG0LD_1LE0RF_1RC1LB_1LB1RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LD_0LG0RD_1RE0LF_1LC1RB_1RB1LA_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_27 : ~halts (TM_from_str "1RB0RC_1LA1RD_1RD1RC_1LE0RF_1LA0LD_1LD1RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LD_1LD1LC_1RE0LF_1RA0RD_1RD1LG_---1LB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_28 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_---1RB_1LF0RG_1LA0LE_1LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_---1LB_1RF0LG_1RA0RE_1RE1LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_29 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RE0LD_1LC1LF_---1RD_1LD0LB_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LE0RD_1RC1RF_---1LD_1RD0RB_0RG0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_30 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RE1LD_0LC1LG_1RF0RE_---1RB_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LE1RD_0RC1RG_1LF0LE_---1LB_1RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_31 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD1RF_1LA0LE_1RB1LD_---1RG_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD1LF_1RA0RE_1LB1RD_---1LG_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_32 : ~halts (TM_from_str "1RB0RC_1LC---_0LE1RD_1LE0RE_1RF0LG_1LA1RA_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_0RE1LD_1RE0LE_1LF0RG_1RA1LA_0RD1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_33 : ~halts (TM_from_str "1RB0RC_1LC---_1LF1RD_0LF1LE_0RG0LD_1RA0RG_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1RF1LD_0RF1RE_0LG0RD_1LA0LG_1LF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_34 : ~halts (TM_from_str "1RB0RC_1LC---_1RC0RD_0RG1LE_1LF0RG_1LG0LA_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1LC0LD_0LG1RE_1RF0LG_1RG0RA_1LA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_35 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RD_1LE0RE_1RF0LG_0LA1RA_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LD_1RE0LE_1LF0RG_0RA1LA_0RD1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_36 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RD_1LE0RE_1RF0LG_1LA1RA_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LD_1RE0LE_1LF0RG_1RA1LA_0RD1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_37 : ~halts (TM_from_str "1RB0RC_1LC---_1RE0LD_0LE0RG_1LF0LA_1RD1LE_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1LE0RD_0RE0LG_1RF0RA_1LD1RE_1LF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_38 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LF_1LD1RD_0RG1LG_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RF_1RD1LD_0LG1RG_0RA0RC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_39 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1LD_1LA0RE_0RC0RF_1RG1LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD1RD_1RA0LE_0LC0LF_1LG1RC_0LA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_40 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1LD_1LA0RE_1LF0RG_0RA---_1RF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD1RD_1RA0LE_1RF0LG_0LA---_1LF1RC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_41 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RG1LD_1LE0LB_1RF0RE_1RA0LF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LG1RD_1RE0RB_1LF0LE_1LA0RF_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_42 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LE0RD_---1LC_1RF1LG_1RA0RE_0LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_0RE0LD_---1RC_1LF1RG_1LA0LE_0RE0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_43 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LE0RD_---1LC_1RF1LG_1RA0RE_0RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_0RE0LD_---1RC_1LF1RG_1LA0LE_0LD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_44 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LE0RD_---1LC_1RF1LG_1RA0RE_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_0RE0LD_---1RC_1LF1RG_1LA0LE_1LD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_45 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LF1RD_---1LE_1RA0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_0RF1LD_---1RE_1LA0LF_1LE1RG_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_46 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_0LE0RF_0RG0LF_1RG1LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_0RE0LF_0LG0RF_1LG1RA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_47 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_0RG0RD_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_0LG0LD_1LA1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_48 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_0RG0RD_1RA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_0LG0LD_1LA1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_49 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_1RG0RD_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_1LG0LD_0RA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_50 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_1RG0RD_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_1LG0LD_0RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_51 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_1RG0RD_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_1LG0LD_0RG0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_52 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF1RD_0RF1LE_0LA1LB_0LG0RA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF1LD_0LF1RE_0RA1RB_0RG0LA_1RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_53 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA0LD_0LB1RG_0RD0LF_1LB0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA0RD_0RB1LG_0LD0RF_1RB0LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_54 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_1RE1RG_1LB0RD_---1RG_0LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0RD_1LE1LG_1RB0LD_---1LG_0RC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_55 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_0LB1LE_1RD0LD_1RG0RF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_0RB1RE_1LD0RD_1LG0LF_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_56 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RE0RD_0RG0RA_1LB1LD_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LE0LD_0LG0LA_1RB1RD_---1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_57 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RE0RD_1RG0RA_1LB1LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LE0LD_1LG0LA_1RB1RD_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_033_58 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LE0LD_1LB1RA_1RF1RA_---1RE_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RE0RD_1RB1LA_1LF1LA_---1LE_0LD0LG") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_59 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LE0LD_1LC0RF_1RF1LC_1RC1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RE0RD_1RC0LF_1LF1RC_1LC1LG_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_60 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1LB_0RG0RE_---0RF_0RA1RF_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1RB_0LG0LE_---0LF_0LA1LF_0RA0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_61 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0RD_1RG1LB_1LA0LF_1LE1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0LD_1LG1RB_1RA0RF_1RE1RD_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_62 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF1RD_---1LE_1LF0LB_1RB0LG_1LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF1LD_---1RE_1RF0RB_1LB0RG_1RE1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_63 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0RA_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0LA_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_64 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0RA_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0LA_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_65 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0RE_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0LE_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_66 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0RE_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0LE_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_67 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LC_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RC_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_68 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LC_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RC_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_69 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LE_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RE_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_70 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LE_0LB1LG_---1RA_1RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RE_0RB1RG_---1LA_1LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_71 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LE_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RE_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_72 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RB_1LA0LB_---1RG_1LF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LB_1RA0RB_---1LG_1RF1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_73 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RB_1LA0LB_---1RG_1RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LB_1RA0RB_---1LG_1LB0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_74 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RB_1LA0LB_---1RG_1RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LB_1RA0RB_---1LG_1LB1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_75 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RB_1LA0LB_---1RG_1RB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LB_1RA0RB_---1LG_1LB1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_76 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RB_1LA0LB_1LG0RF_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LB_1RA0RB_1RG0LF_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_77 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RD_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LD_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_78 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RD_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LD_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_79 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RE_0LB1LG_---1RA_0RC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LE_0RB1RG_---1LA_0LC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_80 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RE_0LB1LG_---1RA_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LE_0RB1RG_---1LA_1LD1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_81 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1RE_0LB1LG_---1RA_1RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1LE_0RB1RG_---1LA_1LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_82 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RG1LD_0LE1RA_1LF1LB_1RA1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LG1RD_0RE1LA_1RF1RB_1LA1RE_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_83 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RG1LD_0LE1RA_1LF1LB_1RC1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LG1RD_0RE1LA_1RF1RB_1LC1RE_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_84 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD0LB_1LA0LC_0RF---_1LG1RF_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD0RB_1RA0RC_0LF---_1RG1LF_1LG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_85 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LC_1LA0LB_0RA1RF_1RG0RC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD1RC_1RA0RB_0LA1LF_1LG0LC_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_86 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD1LC_1LA0LF_---1RF_0LA0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD1RC_1RA0RF_---1LF_0RA0LG_1LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_87 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1RD_0RA0LB_0LF1RF_1LG---_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA1LD_0LA0RB_0RF1LF_1RG---_1RD0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_88 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LA1LD_0RE0LD_1LF1RA_1LB1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RA1RD_0LE0RD_1RF1LA_1RB1LG_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_89 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD0LB_1LE0LD_1RB0LE_0RA1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD0RB_1RE0RD_1LB0RE_0LA1LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_90 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE1LD_0LB1RF_---0LF_1RG0LA_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE1RD_0RB1LF_---0RF_1LG0RA_0LA0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_91 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0LC_1RE1LB_1RB1LE_---1RG_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0RC_1LE1RB_1LB1RE_---1LG_0LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_92 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LC_0RE0LC_---1RA_0RG1RF_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1RC_0LE0RC_---1LA_0LG1LF_0LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_93 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LC_0RE0LC_---1RA_0RG1RF_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1RC_0LE0RC_---1LA_0LG1LF_1RC1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_94 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC1LE_1RF0LE_0RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC1RE_1LF0RE_0LA1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_95 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC1LE_1RF0LE_0RA1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC1RE_1LF0RE_0LA1LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_96 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC0LG_1LF---_1RA1RF_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE0RD_0RC0RG_1RF---_1LA1LF_1RG0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_033_97 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC0LG_1RF---_1RA1RF_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE0RD_0RC0RG_1LF---_1LA1LF_1RG0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_033_98 : ~halts (TM_from_str "1RB0RC_1LC0RG_---1RD_1RE0RE_1LF1LA_1RC0LE_1LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_---1LD_1LE0LE_1RF1RA_1LC0RE_1RG0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_033_99 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LE0LD_0LB0RD_1RF0LD_0RA---_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RE0RD_0RB0LD_1LF0RD_0LA---_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
