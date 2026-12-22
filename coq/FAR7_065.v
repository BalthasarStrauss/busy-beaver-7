(* FAR7_065.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 65/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (11%uint63, 3%uint63); (12%uint63, 4%uint63); (14%uint63, 5%uint63); (16%uint63, 6%uint63); (27%uint63, 7%uint63); (36%uint63, 8%uint63); (46%uint63, 13%uint63); (9%uint63, 17%uint63); (9%uint63, 18%uint63); (9%uint63, 21%uint63); (9%uint63, 23%uint63); (51%uint63, 15%uint63); (9%uint63, 25%uint63); (51%uint63, 15%uint63); (9%uint63, 28%uint63); (10%uint63, 19%uint63); (10%uint63, 20%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (10%uint63, 22%uint63); (11%uint63, 32%uint63); (10%uint63, 24%uint63); (11%uint63, 37%uint63); (10%uint63, 26%uint63); (11%uint63, 42%uint63); (9%uint63, 39%uint63); (10%uint63, 31%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (11%uint63, 47%uint63); (12%uint63, 35%uint63); (14%uint63, 48%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (9%uint63, 45%uint63); (12%uint63, 38%uint63); (14%uint63, 52%uint63); (10%uint63, 40%uint63); (11%uint63, 53%uint63); (14%uint63, 55%uint63); (12%uint63, 41%uint63); (11%uint63, 53%uint63); (14%uint63, 55%uint63); (10%uint63, 43%uint63); (9%uint63, 54%uint63); (12%uint63, 44%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63); (16%uint63, 58%uint63); (9%uint63, 54%uint63); (16%uint63, 59%uint63); (12%uint63, 44%uint63); (10%uint63, 43%uint63); (16%uint63, 59%uint63); (27%uint63, 60%uint63); (27%uint63, 61%uint63); (27%uint63, 62%uint63); (27%uint63, 62%uint63); (36%uint63, 63%uint63); (36%uint63, 63%uint63); (36%uint63, 63%uint63); (46%uint63, 13%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (16%uint63, 3%uint63); (22%uint63, 4%uint63); (28%uint63, 5%uint63); (38%uint63, 6%uint63); (47%uint63, 7%uint63); (63%uint63, 17%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (10%uint63, 8%uint63); (16%uint63, 19%uint63); (16%uint63, 20%uint63); (10%uint63, 9%uint63); (16%uint63, 23%uint63); (13%uint63, 14%uint63); (10%uint63, 15%uint63); (63%uint63, 26%uint63); (16%uint63, 25%uint63); (22%uint63, 30%uint63); (22%uint63, 31%uint63); (13%uint63, 18%uint63); (10%uint63, 21%uint63); (22%uint63, 34%uint63); (16%uint63, 29%uint63); (22%uint63, 43%uint63); (63%uint63, 42%uint63); (13%uint63, 24%uint63); (10%uint63, 27%uint63); (22%uint63, 50%uint63); (28%uint63, 32%uint63); (28%uint63, 33%uint63); (38%uint63, 35%uint63); (38%uint63, 36%uint63); (28%uint63, 39%uint63); (47%uint63, 52%uint63); (47%uint63, 53%uint63); (16%uint63, 44%uint63); (10%uint63, 40%uint63); (38%uint63, 41%uint63); (13%uint63, 37%uint63); (47%uint63, 57%uint63); (63%uint63, 42%uint63); (28%uint63, 46%uint63); (22%uint63, 62%uint63); (16%uint63, 49%uint63); (38%uint63, 48%uint63); (10%uint63, 51%uint63); (47%uint63, 57%uint63); (22%uint63, 62%uint63); (28%uint63, 54%uint63); (13%uint63, 45%uint63); (63%uint63, 55%uint63); (63%uint63, 56%uint63); (38%uint63, 48%uint63); (63%uint63, 59%uint63); (63%uint63, 59%uint63); (63%uint63, 56%uint63); (16%uint63, 49%uint63); (63%uint63, 42%uint63); (16%uint63, 29%uint63); (16%uint63, 29%uint63); (28%uint63, 54%uint63); (10%uint63, 51%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (18%uint63, 4%uint63); (29%uint63, 5%uint63); (44%uint63, 6%uint63); (55%uint63, 7%uint63); (59%uint63, 38%uint63); (61%uint63, 26%uint63); (9%uint63, 14%uint63); (61%uint63, 28%uint63); (9%uint63, 17%uint63); (9%uint63, 21%uint63); (61%uint63, 31%uint63); (11%uint63, 16%uint63); (18%uint63, 8%uint63); (12%uint63, 15%uint63); (11%uint63, 20%uint63); (9%uint63, 25%uint63); (18%uint63, 10%uint63); (12%uint63, 19%uint63); (11%uint63, 24%uint63); (61%uint63, 33%uint63); (18%uint63, 13%uint63); (12%uint63, 23%uint63); (11%uint63, 30%uint63); (44%uint63, 39%uint63); (18%uint63, 22%uint63); (44%uint63, 40%uint63); (9%uint63, 35%uint63); (12%uint63, 27%uint63); (44%uint63, 41%uint63); (61%uint63, 37%uint63); (44%uint63, 42%uint63); (18%uint63, 32%uint63); (11%uint63, 36%uint63); (12%uint63, 34%uint63); (44%uint63, 42%uint63); (62%uint63, 38%uint63); (55%uint63, 50%uint63); (55%uint63, 51%uint63); (55%uint63, 52%uint63); (55%uint63, 52%uint63); (18%uint63, 45%uint63); (9%uint63, 46%uint63); (61%uint63, 37%uint63); (11%uint63, 47%uint63); (12%uint63, 43%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (59%uint63, 48%uint63); (59%uint63, 49%uint63); (59%uint63, 49%uint63); (18%uint63, 45%uint63); (11%uint63, 56%uint63); (9%uint63, 54%uint63); (12%uint63, 53%uint63); (12%uint63, 53%uint63); (11%uint63, 57%uint63); (9%uint63, 58%uint63); (11%uint63, 57%uint63); (9%uint63, 35%uint63); (9%uint63, 60%uint63); (9%uint63, 60%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 24%uint63); (12%uint63, 3%uint63); (7%uint63, 31%uint63); (15%uint63, 32%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (25%uint63, 39%uint63); (12%uint63, 5%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (12%uint63, 6%uint63); (22%uint63, 41%uint63); (23%uint63, 42%uint63); (12%uint63, 8%uint63); (26%uint63, 45%uint63); (28%uint63, 46%uint63); (29%uint63, 47%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (52%uint63, 56%uint63); (30%uint63, 53%uint63); (12%uint63, 11%uint63); (30%uint63, 53%uint63); (12%uint63, 13%uint63); (12%uint63, 14%uint63); (12%uint63, 14%uint63); (52%uint63, 56%uint63); (44%uint63, 43%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (49%uint63, 48%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (54%uint63, 50%uint63); (55%uint63, 51%uint63); (52%uint63, 56%uint63); (18%uint63, 59%uint63); (55%uint63, 62%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (52%uint63, 56%uint63); (18%uint63, 59%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63); (57%uint63, 32%uint63); (55%uint63, 63%uint63); (18%uint63, 59%uint63); (18%uint63, 59%uint63); (52%uint63, 56%uint63); (12%uint63, 60%uint63); (23%uint63, 61%uint63); (49%uint63, 48%uint63); (58%uint63, 34%uint63); (55%uint63, 51%uint63); (52%uint63, 56%uint63); (52%uint63, 56%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (8%uint63, 3%uint63); (4%uint63, 32%uint63); (5%uint63, 35%uint63); (9%uint63, 30%uint63); (13%uint63, 31%uint63); (17%uint63, 33%uint63); (18%uint63, 34%uint63); (8%uint63, 10%uint63); (8%uint63, 11%uint63); (6%uint63, 35%uint63); (7%uint63, 35%uint63); (23%uint63, 38%uint63); (8%uint63, 14%uint63); (12%uint63, 35%uint63); (27%uint63, 39%uint63); (28%uint63, 40%uint63); (8%uint63, 19%uint63); (8%uint63, 20%uint63); (15%uint63, 35%uint63); (16%uint63, 35%uint63); (29%uint63, 44%uint63); (21%uint63, 35%uint63); (8%uint63, 22%uint63); (29%uint63, 44%uint63); (24%uint63, 35%uint63); (24%uint63, 35%uint63); (8%uint63, 25%uint63); (8%uint63, 26%uint63); (8%uint63, 26%uint63); (45%uint63, 36%uint63); (52%uint63, 37%uint63); (43%uint63, 62%uint63); (54%uint63, 41%uint63); (55%uint63, 42%uint63); (57%uint63, 63%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (55%uint63, 49%uint63); (55%uint63, 50%uint63); (55%uint63, 51%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (48%uint63, 30%uint63); (55%uint63, 51%uint63); (13%uint63, 53%uint63); (61%uint63, 56%uint63); (46%uint63, 35%uint63); (8%uint63, 47%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (13%uint63, 53%uint63); (52%uint63, 37%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (55%uint63, 42%uint63); (48%uint63, 30%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (48%uint63, 30%uint63); (8%uint63, 20%uint63); (43%uint63, 62%uint63); (43%uint63, 62%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 7%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 8%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (38%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 47%uint63); (2%uint63, 60%uint63); (2%uint63, 48%uint63); (20%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 61%uint63); (2%uint63, 51%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (19%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (62%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 61%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (12%uint63, 2%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 3%uint63); (12%uint63, 4%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 2%uint63); (14%uint63, 2%uint63); (15%uint63, 2%uint63); (16%uint63, 2%uint63); (17%uint63, 2%uint63); (18%uint63, 2%uint63); (19%uint63, 2%uint63); (20%uint63, 2%uint63); (20%uint63, 2%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (12%uint63, 11%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (53%uint63, 2%uint63); (54%uint63, 2%uint63); (55%uint63, 2%uint63); (56%uint63, 2%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 8%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (2%uint63, 7%uint63); (38%uint63, 23%uint63); (6%uint63, 41%uint63); (40%uint63, 23%uint63); (42%uint63, 23%uint63); (43%uint63, 23%uint63); (2%uint63, 9%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (58%uint63, 27%uint63); (59%uint63, 28%uint63); (48%uint63, 23%uint63); (2%uint63, 10%uint63); (49%uint63, 23%uint63); (2%uint63, 11%uint63); (49%uint63, 23%uint63); (44%uint63, 46%uint63); (45%uint63, 47%uint63); (2%uint63, 17%uint63); (2%uint63, 19%uint63); (2%uint63, 21%uint63); (50%uint63, 53%uint63); (51%uint63, 54%uint63); (52%uint63, 55%uint63); (2%uint63, 21%uint63); (61%uint63, 29%uint63); (56%uint63, 57%uint63); (62%uint63, 32%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (62%uint63, 34%uint63); (62%uint63, 35%uint63); (2%uint63, 31%uint63); (62%uint63, 35%uint63); (2%uint63, 33%uint63); (12%uint63, 41%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (18%uint63, 41%uint63); (20%uint63, 41%uint63); (2%uint63, 39%uint63); (2%uint63, 39%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (24%uint63, 41%uint63); (25%uint63, 41%uint63); (26%uint63, 41%uint63); (2%uint63, 7%uint63); (30%uint63, 41%uint63); (2%uint63, 16%uint63); (2%uint63, 16%uint63); (2%uint63, 7%uint63); (2%uint63, 16%uint63); (2%uint63, 16%uint63); (30%uint63, 41%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (52%uint63, 27%uint63); (55%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 53%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 53%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 38%uint63); (2%uint63, 33%uint63); (2%uint63, 39%uint63); (2%uint63, 34%uint63); (2%uint63, 40%uint63); (2%uint63, 35%uint63); (19%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (37%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 59%uint63); (41%uint63, 21%uint63); (2%uint63, 60%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (19%uint63, 3%uint63); (36%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 12%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (36%uint63, 29%uint63); (60%uint63, 13%uint63); (61%uint63, 14%uint63); (36%uint63, 15%uint63); (36%uint63, 16%uint63); (36%uint63, 24%uint63); (36%uint63, 25%uint63); (38%uint63, 20%uint63); (38%uint63, 21%uint63); (8%uint63, 27%uint63); (61%uint63, 22%uint63); (61%uint63, 23%uint63); (36%uint63, 26%uint63); (36%uint63, 28%uint63); (36%uint63, 30%uint63); (36%uint63, 31%uint63); (36%uint63, 33%uint63); (38%uint63, 47%uint63); (36%uint63, 35%uint63); (36%uint63, 29%uint63); (36%uint63, 29%uint63); (36%uint63, 29%uint63); (38%uint63, 40%uint63); (36%uint63, 42%uint63); (38%uint63, 41%uint63); (36%uint63, 43%uint63); (8%uint63, 39%uint63); (8%uint63, 17%uint63); (8%uint63, 18%uint63); (38%uint63, 51%uint63); (61%uint63, 44%uint63); (61%uint63, 45%uint63); (36%uint63, 29%uint63); (36%uint63, 29%uint63); (36%uint63, 46%uint63); (36%uint63, 48%uint63); (36%uint63, 35%uint63); (61%uint63, 62%uint63); (36%uint63, 35%uint63); (38%uint63, 55%uint63); (38%uint63, 56%uint63); (61%uint63, 62%uint63); (38%uint63, 53%uint63); (61%uint63, 54%uint63); (36%uint63, 28%uint63); (61%uint63, 45%uint63); (61%uint63, 45%uint63); (38%uint63, 58%uint63); (61%uint63, 59%uint63); (36%uint63, 28%uint63); (8%uint63, 27%uint63); (8%uint63, 27%uint63); (36%uint63, 16%uint63); (38%uint63, 51%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (19%uint63, 21%uint63); (57%uint63, 21%uint63); (38%uint63, 21%uint63); (59%uint63, 21%uint63); (39%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (39%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 51%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (2%uint63, 58%uint63); (62%uint63, 21%uint63); (2%uint63, 60%uint63); (62%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 45%uint63); (35%uint63, 27%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 31%uint63); (8%uint63, 32%uint63); (6%uint63, 30%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (17%uint63, 44%uint63); (11%uint63, 30%uint63); (18%uint63, 46%uint63); (20%uint63, 48%uint63); (5%uint63, 10%uint63); (25%uint63, 50%uint63); (26%uint63, 54%uint63); (28%uint63, 55%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (15%uint63, 30%uint63); (16%uint63, 30%uint63); (5%uint63, 14%uint63); (19%uint63, 30%uint63); (29%uint63, 56%uint63); (29%uint63, 56%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (5%uint63, 22%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (42%uint63, 43%uint63); (35%uint63, 31%uint63); (36%uint63, 31%uint63); (42%uint63, 57%uint63); (42%uint63, 58%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (42%uint63, 59%uint63); (42%uint63, 60%uint63); (42%uint63, 61%uint63); (42%uint63, 62%uint63); (42%uint63, 62%uint63); (11%uint63, 30%uint63); (36%uint63, 31%uint63); (45%uint63, 31%uint63); (63%uint63, 34%uint63); (47%uint63, 31%uint63); (63%uint63, 34%uint63); (49%uint63, 31%uint63); (63%uint63, 34%uint63); (51%uint63, 31%uint63); (63%uint63, 34%uint63); (63%uint63, 34%uint63); (63%uint63, 34%uint63); (52%uint63, 31%uint63); (53%uint63, 31%uint63); (53%uint63, 31%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (5%uint63, 9%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 31%uint63); (8%uint63, 32%uint63); (6%uint63, 30%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (15%uint63, 39%uint63); (11%uint63, 30%uint63); (18%uint63, 41%uint63); (20%uint63, 43%uint63); (5%uint63, 10%uint63); (24%uint63, 44%uint63); (26%uint63, 45%uint63); (27%uint63, 46%uint63); (16%uint63, 30%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (17%uint63, 30%uint63); (5%uint63, 14%uint63); (19%uint63, 30%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (5%uint63, 21%uint63); (23%uint63, 30%uint63); (5%uint63, 22%uint63); (25%uint63, 30%uint63); (28%uint63, 30%uint63); (5%uint63, 22%uint63); (28%uint63, 30%uint63); (37%uint63, 60%uint63); (33%uint63, 31%uint63); (36%uint63, 31%uint63); (56%uint63, 34%uint63); (58%uint63, 61%uint63); (59%uint63, 62%uint63); (57%uint63, 35%uint63); (11%uint63, 30%uint63); (59%uint63, 62%uint63); (50%uint63, 31%uint63); (59%uint63, 62%uint63); (51%uint63, 31%uint63); (59%uint63, 62%uint63); (52%uint63, 31%uint63); (53%uint63, 31%uint63); (54%uint63, 31%uint63); (55%uint63, 31%uint63); (55%uint63, 31%uint63); (59%uint63, 62%uint63); (59%uint63, 62%uint63); (57%uint63, 35%uint63); (57%uint63, 35%uint63); (57%uint63, 35%uint63); (57%uint63, 35%uint63); (57%uint63, 35%uint63); (57%uint63, 35%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (11%uint63, 30%uint63); (11%uint63, 30%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (57%uint63, 38%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 33%uint63); (8%uint63, 34%uint63); (6%uint63, 32%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (15%uint63, 57%uint63); (13%uint63, 32%uint63); (16%uint63, 59%uint63); (18%uint63, 61%uint63); (23%uint63, 63%uint63); (24%uint63, 63%uint63); (5%uint63, 10%uint63); (25%uint63, 63%uint63); (17%uint63, 32%uint63); (19%uint63, 32%uint63); (5%uint63, 11%uint63); (22%uint63, 32%uint63); (5%uint63, 12%uint63); (29%uint63, 63%uint63); (29%uint63, 63%uint63); (5%uint63, 14%uint63); (26%uint63, 32%uint63); (27%uint63, 32%uint63); (28%uint63, 32%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (28%uint63, 32%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (50%uint63, 51%uint63); (30%uint63, 33%uint63); (31%uint63, 33%uint63); (50%uint63, 58%uint63); (50%uint63, 60%uint63); (52%uint63, 36%uint63); (53%uint63, 36%uint63); (54%uint63, 36%uint63); (55%uint63, 36%uint63); (56%uint63, 36%uint63); (56%uint63, 36%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (13%uint63, 32%uint63); (31%uint63, 33%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (37%uint63, 33%uint63); (31%uint63, 33%uint63); (38%uint63, 33%uint63); (31%uint63, 33%uint63); (39%uint63, 33%uint63); (31%uint63, 33%uint63); (40%uint63, 33%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 33%uint63); (9%uint63, 34%uint63); (6%uint63, 32%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (15%uint63, 53%uint63); (16%uint63, 55%uint63); (13%uint63, 32%uint63); (17%uint63, 57%uint63); (23%uint63, 58%uint63); (24%uint63, 59%uint63); (5%uint63, 10%uint63); (25%uint63, 60%uint63); (18%uint63, 32%uint63); (19%uint63, 32%uint63); (22%uint63, 32%uint63); (5%uint63, 11%uint63); (5%uint63, 12%uint63); (29%uint63, 61%uint63); (29%uint63, 61%uint63); (5%uint63, 14%uint63); (26%uint63, 32%uint63); (27%uint63, 32%uint63); (28%uint63, 32%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (28%uint63, 32%uint63); (43%uint63, 35%uint63); (44%uint63, 36%uint63); (62%uint63, 63%uint63); (30%uint63, 33%uint63); (31%uint63, 33%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (45%uint63, 36%uint63); (46%uint63, 36%uint63); (47%uint63, 36%uint63); (48%uint63, 36%uint63); (49%uint63, 36%uint63); (49%uint63, 36%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (5%uint63, 8%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (37%uint63, 33%uint63); (62%uint63, 63%uint63); (38%uint63, 33%uint63); (62%uint63, 63%uint63); (39%uint63, 33%uint63); (40%uint63, 33%uint63); (41%uint63, 33%uint63); (42%uint63, 33%uint63); (42%uint63, 33%uint63); (13%uint63, 32%uint63); (31%uint63, 33%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_065_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LA_1RE0LD_0RF0RE_1LC0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1RA_1LE0RD_0LF0LE_1RC0LG_---1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LA_1RE0LD_0RF0RE_1LC1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1RA_1LE0RD_0LF0LE_1RC1LG_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD0RF_1LA1LD_0LB1LB_0RG---_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RE_0RD0LF_1RA1RD_0RB1RB_0LG---_0RC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_03 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD0RF_1LA1LD_0LC1LB_0RG---_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RE_0RD0LF_1RA1RD_0RC1RB_0LG---_0RC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD0RF_1LA1LD_0LD1LB_0RG---_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RE_0RD0LF_1RA1RD_0RD1RB_0LG---_0RC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_05 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD0RF_1LA1LD_0RG1LB_0RG---_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0RE_0RD0LF_1RA1RD_0LG1RB_0LG---_0RC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_06 : ~halts (TM_from_str "1RB1RA_1RC0RA_0RD1RG_1LD1LE_0RA0LF_1RA0LE_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LA_0LD1LG_1RD1RE_0LA0RF_1LA0RE_---1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_07 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1RF_1LA0LE_0LB0LD_1LB1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1LF_1RA0RE_0RB0RD_1RB1LG_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_08 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LE_0LG0LE_1RA0RF_0LC---_0LB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RE_0RG0RE_1LA0LF_0RC---_0RB1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_09 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RB_0LE0LC_1RA0RF_0LG---_0LG0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LB_0RE0RC_1LA0LF_0RG---_0RG0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_10 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RF_0LE1LD_0LF1RE_1RG0LC_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LF_0RE1RD_0RF1LE_1LG0RC_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_11 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RF_0LE1LD_0LF1RE_1RG0LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LF_0RE1RD_0RF1LE_1LG0RC_1LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_12 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_1LA0LC_1RF0RD_0RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_1RA0RC_1LF0LD_0LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LE_0RA0LC_1RF0LE_0LF1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RE_0LA0RC_1LF0RE_0RF1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LD_0LF0RE_1RA1LC_1LE0LE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RD_0RF0LE_1LA1RC_1RE0RE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_15 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RA_0RG1LE_0LA0LF_1LB0LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LA_0LG1RE_0RA0RF_1RB0RC_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_16 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RA_1LA0LE_0RG0LF_0LC1LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LA_1RA0RE_0LG0RF_0RC1RC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_17 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RA_1LA0LE_1RG0LF_0LC1LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LA_1RA0RE_1LG0RF_0RC1RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_18 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RA_1LA0LE_1RG0LF_0LC1LC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LA_1RA0RE_1LG0RF_0RC1RC_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_19 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RA_0RB0LE_1RB0LD_0RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LA_0LB0RE_1LB0RD_0LB1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_20 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RA_0RB0LE_1RB0LD_0RE1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LA_0LB0RE_1LB0RD_0LE1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_21 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD1LE_1LB0RA_1LD1LF_1LC0LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LG_0LD1RE_1RB0LA_1RD1RF_1RC0RC_---1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_22 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LD_0LF0RE_1RA1LC_1LE0LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0RD_0RF0LE_1LA1RC_1RE0RE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_23 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RC_1LE0LC_1RF0RD_---0RA_1RE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LC_1RE0RC_1LF0LD_---0LA_1LE1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_24 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RC_1LE0LC_1RF0RD_---0RA_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LC_1RE0RC_1LF0LD_---0LA_1LE1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_25 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RC_1LE0LC_1RF0RD_---0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LC_1RE0RC_1LF0LD_---0LG_1LE1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_26 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RA1LD_1LB0LE_1LF1LE_0RG0LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LA1RD_1RB0RE_1RF1RE_0LG0RA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_27 : ~halts (TM_from_str "1RB1RB_0LC1RF_1RD0RD_1LE0LB_1LC0LD_0RG---_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_0RC1LF_1LD0LD_1RE0RB_1RC0RD_0LG---_0LB1LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_28 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0LE_1LE0RG_0LF1LB_1RC1LE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_0LC0LA_1LD0RE_1RE0LG_0RF1RB_1LC1RE_0LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_29 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LB_0LF1RF_1RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RB_0RF1LF_1LG0LA_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_30 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LB_1LF1RF_0RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RB_1RF1LF_0LG0LA_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_31 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LB_1LF1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RB_1RF1LF_1LG0LA_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_32 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LB_1LF1RF_1RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RB_1RF1LF_1LG0LA_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_33 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LB_1LF1RF_1RG0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RB_1RF1LF_1LG0LA_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_34 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LD1LB_1RA1LF_1LE1RF_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LE_0RD1RB_1LA1RF_1RE1LF_1LG0RC_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_35 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RG0LD_1LE1RB_1LF0LB_1RB0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LG0RD_1RE1LB_1RF0RB_1LB0LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_36 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_1LB0RA_---0RF_1RD0RC_0RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC0LG_1LE0RD_1RB0LA_---0LF_1LD0LC_0LB0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_37 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LG0LD_1RE1LC_0RF---_0RB1RA_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC1LE_0RG0RD_1LE1RC_0LF---_0LB1LA_0RA0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_38 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE0LD_1LB0RC_1RA0RD_---1RG_0LG0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1RC1LF_1LE0RD_1RB0LC_1LA0LD_---1LG_0RG0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_39 : ~halts (TM_from_str "1RB1RB_1RC0LC_1RD0RF_1LE---_1RC1LE_1RA0LG_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC0RC_1LD0LF_1RE---_1LC1RE_1LA0RG_1RF1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_40 : ~halts (TM_from_str "1RB1RB_1RC0LC_1RD0RG_1LE---_0RF1LE_1LG1LB_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC0RC_1LD0LG_1RE---_0LF1RE_1RG1RB_1LA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_41 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RB_0RA0RE_1RD1LF_0LE0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1LB_0LA0LE_1LD1RF_0RE0RD_0RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_42 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0LF_1RE0LE_1LD1LC_0LB1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0RF_1LE0RE_1RD1RC_0RB1RA_0LB---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_43 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0LF_1RE0LE_1LD1LC_1LA1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0RF_1LE0RE_1RD1RC_1RA1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_44 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0LF_1RE0LE_1LD1LC_1RD1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0RF_1LE0RE_1RD1RC_1LD1RA_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_45 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1LB0LC_0RF1RG_---1RC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LE_1RB0RC_0LF1LG_---1LC_1LA0RF") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_46 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD---_1LD1RE_1RG0LB_1LB1LE_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0RF_0LD---_1RD1LE_1LG0RB_1RB1RE_0RG0LA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_47 : ~halts (TM_from_str "1RB1RC_0LA0LF_1LD0LE_0RB0LE_0LF0LC_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0RF_1RD0RE_0LB0RE_0RF0RC_1LF0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_48 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0RF_1RE1RA_1LF1LE_0RG0LE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD0LF_1LE1LA_1RF1RE_0LG0RE_---1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_49 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0RF_1RE1RA_1LF1LE_1RG0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD0LF_1LE1LA_1RF1RE_1LG0RE_---0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_50 : ~halts (TM_from_str "1RB1RC_0LA0RB_1LD0RF_1LF1LE_0LD1LD_1RG1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LB_1RD0LF_1RF1RE_0RD1RD_1LG1RB_---0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_51 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD0RE_---1LE_1LF0RA_0LG1LG_1RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LD_1RD0LE_---1RE_1RF0LA_0RG1RG_1LE1RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_52 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD---_1LE0RF_0LF1LE_1RA0LG_1LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD---_1RE0LF_0RF1RE_1LA0RG_1RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_53 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD1LD_1LA0LE_1LB0LC_1RD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA0LF_1LD1RD_1RA0RE_1RB0RC_1LD0LG_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_54 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD0RB_1RE1RG_1LF0RA_1LD0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1RE_0LD0LB_1LE1LG_1RF0LA_1RD0RF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_55 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RB_1RE1RG_1LF0RA_1LD0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1RE_0LD1LB_1LE1LG_1RF0LA_1RD0RF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_56 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RC_1RE1RG_1LF0RA_1LD0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1RE_0LD1LC_1LE1LG_1RF0LA_1RD0RF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_57 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD0RA_0LE1RG_1LF1LC_1RB1LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1LB_0LD0LA_0RE1LG_1RF1RC_1LB1RE_---0RF") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_58 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD1LE_1LE0LE_0LF0LD_1RA0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD1RE_1RE0RE_0RF0RD_1LA0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_59 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD1LE_0RE0RB_1RF0LF_1LA1LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RA1LG_1LD1RE_0LE0LB_1LF0RF_1RA1RD_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_60 : ~halts (TM_from_str "1RB1RC_0LB0RC_1RD0LE_1LE0RF_---0LF_1RG1LA_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RB0LC_1LD0RE_1RE0LF_---0RF_1LG1RA_1LA0LG") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_61 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0RD_1RE0LF_1RC0RA_0LG0RD_1LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC---_1LF0LD_1LE0RF_1LC0LA_0RG0LD_1RD1RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_62 : ~halts (TM_from_str "1RB1RC_0LC0LB_1LE1LD_0LB0RF_1RD1LD_0RG0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0RB_1RE1RD_0RB0LF_1LD1RD_0LG0LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_63 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RA0LD_1RE1LC_1LB0RF_0RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0RE_1LA0RD_1LE1RC_1RB0LF_0LG---_0LA1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_64 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RA0RD_1LB---_0LF0LE_1LG1LE_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0LE_1LA0LD_1RB---_0RF0RE_1RG1RE_1LA0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_65 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RA0RD_1LB0RG_0LF0LE_1LC1LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0LE_1LA0LD_1RB0LG_0RF0RE_1RC1RE_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_66 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RA0RD_1LB0RG_0LF0LE_1LC1LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0LE_1LA0LD_1RB0LG_0RF0RE_1RC1RE_1LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_67 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LE1LD_0LB0RA_1RE1RF_1LG---_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC0LG_0RE1RD_0RB0LA_1LE1LF_1RG---_1LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_68 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE0LD_1RC1LF_1LB0RG_1LC1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC1RA_1LE0RD_1LC1RF_1RB0LG_1RC1RE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_69 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE1RD_0RC---_0RF0LB_1RG0LG_1LF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC1RA_1LE1LD_0LC---_0LF0RB_1LG0RG_1RF1RE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_70 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RD1RC_1RE1RG_1LF0RA_1LD0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC1RE_0LD1LC_1LE1LG_1RF0LA_1RD0RF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_71 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RE0LD_0LB0RC_0RA1RG_0LC1LD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0RC1RF_1LE0RD_0RB0LC_0LA1LG_0RC1RD_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_72 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE1RF_1LF1LG_1RD0LE_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RG_1RE1LF_1RF1RG_1LD0RE_0RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_73 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1LG_1LE0RD_1LF1RE_1RA0LF_1LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC---_1LD1RG_1RE0LD_1RF1LE_1LA0RF_1RC0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_74 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RA_1LD0LE_1RF0LG_1LE0RA_0LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LA_1RD0RE_1LF0RG_1RE0LA_0RF0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_75 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LB1RD_1RC0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0RA_1RB1LD_1LC0RE_1LF1RE_0LG1RD_---0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_76 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD0LG_1LE0LB_1RF0LD_0RA1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LE_1LD0RG_1RE0RB_1LF0RD_0LA1LE_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_77 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD0LG_1LE0LB_1RF0LD_0RA1RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LE_1LD0RG_1RE0RB_1LF0RD_0LA1LE_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_78 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD1LG_1LE0LB_1RF0LD_0RA1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LE_1LD1RG_1RE0RB_1LF0RD_0LA1LE_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_79 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD1LG_1LE0LB_1RF0LD_0RA1RE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LE_1LD1RG_1RE0RB_1LF0RD_0LA1LE_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_80 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RB_1LE1LD_1LB0LE_---1RG_1LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LB_1RE1RD_1RB0RE_---1LG_1RG1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_81 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RB_1LE1LD_1LB0LE_---1RG_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LB_1RE1RD_1RB0RE_---1LG_1LC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_82 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RG_0LE0LC_1RA0LD_0RE0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LG_0RE0RC_1LA0RD_0LE0RG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_83 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RG_0LE0LC_1RA0LD_0RE0RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LG_0RE0RC_1LA0RD_0LE0LC_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_84 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD0RA_1LE1LC_0LF0LE_1RB1LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD0LA_1RE1RC_0RF0RE_1LB1RD_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_85 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD1RC_1LE0LE_0LF0RF_1RA1LD_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD1LC_1RE0RE_0RF0LF_1LA1RD_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_86 : ~halts (TM_from_str "1RB1RC_0RC1LD_1RD0RA_1LE0RG_1RA1LF_1LB0LF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1RD_1LD0LA_1RE0LG_1LA1RF_1RB0RF_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_065_87 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RF_0LA1LE_0LB0LC_1RG0RD_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LF_0RA1RE_0RB0RC_1LG0LD_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_88 : ~halts (TM_from_str "1RB1RC_0RC1RB_0LD1RG_1LE0LF_0LA0LF_1LE0RB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LB_0RD1LG_1RE0RF_0RA0RF_1RE0LB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_89 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE0LG_1LA0RF_0RA---_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE0RG_1RA0LF_0LA---_0RC0RE") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_90 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE0LG_1LA0RF_0RA---_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE0RG_1RA0LF_0LA---_0RC1LB") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_91 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE0LG_1LA0RF_1LB---_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE0RG_1RA0LF_1RB---_0RC0RE") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_065_92 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE0LG_1LA0RF_1LB---_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE0RG_1RA0LF_1RB---_0RC1LB") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_93 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0LE_1LA0LA_0RG0LC_0LE0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0RE_1RA0RA_0LG0RC_0RE0LE_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_94 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0LE_1LA0LA_0RG0LC_1LA0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0RE_1RA0RA_0LG0RC_1RA0LE_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_95 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RA_1LE0RD_1RF0LE_0RC1RD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LA_1RE0LD_1LF0RE_0LC1LD_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_96 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD0RE_1LA1LE_1LF0LE_1LD0RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD0LE_1RA1RE_1RF0RE_1RD0LA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_97 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0LD_1RD1LC_1LF0RE_1RG1LD_1RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA---_1RE0RD_1LD1RC_1RF0LE_1LG1RD_1LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_065_98 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0LD_1RF1LC_1LD0RE_1RG1RE_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA---_1RE0RD_1LF1RC_1RD0LE_1LG1LE_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_065_99 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_1LE1RF_0LE0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_---1LD_1RE1LF_0RE0RF_0RB0RG_1RF1RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
