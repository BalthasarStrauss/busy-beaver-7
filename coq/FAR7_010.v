(* FAR7_010.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 10/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (28%uint63, 4%uint63); (31%uint63, 5%uint63); (6%uint63, 24%uint63); (7%uint63, 30%uint63); (61%uint63, 8%uint63); (61%uint63, 9%uint63); (10%uint63, 34%uint63); (11%uint63, 36%uint63); (61%uint63, 12%uint63); (61%uint63, 13%uint63); (14%uint63, 40%uint63); (15%uint63, 41%uint63); (61%uint63, 16%uint63); (61%uint63, 17%uint63); (19%uint63, 42%uint63); (20%uint63, 44%uint63); (20%uint63, 44%uint63); (61%uint63, 18%uint63); (61%uint63, 18%uint63); (23%uint63, 22%uint63); (25%uint63, 27%uint63); (54%uint63, 26%uint63); (38%uint63, 32%uint63); (59%uint63, 33%uint63); (50%uint63, 30%uint63); (29%uint63, 46%uint63); (28%uint63, 49%uint63); (59%uint63, 35%uint63); (48%uint63, 37%uint63); (28%uint63, 49%uint63); (25%uint63, 43%uint63); (50%uint63, 30%uint63); (48%uint63, 51%uint63); (50%uint63, 30%uint63); (48%uint63, 52%uint63); (25%uint63, 47%uint63); (54%uint63, 55%uint63); (59%uint63, 35%uint63); (48%uint63, 56%uint63); (48%uint63, 57%uint63); (48%uint63, 57%uint63); (39%uint63, 53%uint63); (48%uint63, 57%uint63); (59%uint63, 35%uint63); (29%uint63, 46%uint63); (45%uint63, 58%uint63); (54%uint63, 63%uint63); (6%uint63, 24%uint63); (61%uint63, 9%uint63); (25%uint63, 47%uint63); (25%uint63, 47%uint63); (29%uint63, 46%uint63); (28%uint63, 49%uint63); (50%uint63, 30%uint63); (25%uint63, 47%uint63); (25%uint63, 47%uint63); (29%uint63, 46%uint63); (28%uint63, 49%uint63); (50%uint63, 30%uint63); (28%uint63, 49%uint63); (50%uint63, 30%uint63); (50%uint63, 30%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (42%uint63, 26%uint63); (43%uint63, 27%uint63); (45%uint63, 28%uint63); (47%uint63, 29%uint63); (47%uint63, 29%uint63); (52%uint63, 21%uint63); (2%uint63, 30%uint63); (53%uint63, 21%uint63); (2%uint63, 32%uint63); (53%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (19%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 54%uint63); (2%uint63, 63%uint63); (2%uint63, 55%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 39%uint63); (2%uint63, 39%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 29%uint63); (11%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 6%uint63); (16%uint63, 32%uint63); (17%uint63, 7%uint63); (20%uint63, 8%uint63); (21%uint63, 9%uint63); (23%uint63, 10%uint63); (24%uint63, 12%uint63); (18%uint63, 29%uint63); (26%uint63, 13%uint63); (26%uint63, 13%uint63); (19%uint63, 29%uint63); (22%uint63, 29%uint63); (33%uint63, 57%uint63); (25%uint63, 29%uint63); (34%uint63, 42%uint63); (35%uint63, 43%uint63); (27%uint63, 29%uint63); (28%uint63, 29%uint63); (36%uint63, 46%uint63); (30%uint63, 29%uint63); (31%uint63, 29%uint63); (37%uint63, 47%uint63); (31%uint63, 29%uint63); (38%uint63, 50%uint63); (39%uint63, 51%uint63); (11%uint63, 41%uint63); (40%uint63, 55%uint63); (40%uint63, 55%uint63); (11%uint63, 54%uint63); (56%uint63, 57%uint63); (44%uint63, 57%uint63); (45%uint63, 57%uint63); (48%uint63, 57%uint63); (49%uint63, 57%uint63); (52%uint63, 57%uint63); (53%uint63, 57%uint63); (53%uint63, 57%uint63); (58%uint63, 63%uint63); (11%uint63, 54%uint63); (11%uint63, 54%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (11%uint63, 54%uint63); (11%uint63, 54%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (11%uint63, 54%uint63); (11%uint63, 54%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (61%uint63, 63%uint63); (11%uint63, 54%uint63); (62%uint63, 57%uint63); (11%uint63, 54%uint63); (19%uint63, 29%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (19%uint63, 29%uint63); (62%uint63, 57%uint63); (15%uint63, 59%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 43%uint63); (18%uint63, 12%uint63); (18%uint63, 13%uint63); (18%uint63, 14%uint63); (18%uint63, 15%uint63); (8%uint63, 10%uint63); (8%uint63, 11%uint63); (49%uint63, 4%uint63); (50%uint63, 5%uint63); (20%uint63, 43%uint63); (21%uint63, 43%uint63); (30%uint63, 43%uint63); (31%uint63, 43%uint63); (51%uint63, 6%uint63); (52%uint63, 7%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (8%uint63, 24%uint63); (8%uint63, 25%uint63); (18%uint63, 32%uint63); (18%uint63, 33%uint63); (52%uint63, 22%uint63); (52%uint63, 23%uint63); (18%uint63, 34%uint63); (18%uint63, 34%uint63); (52%uint63, 26%uint63); (52%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (36%uint63, 43%uint63); (37%uint63, 43%uint63); (37%uint63, 43%uint63); (52%uint63, 27%uint63); (8%uint63, 35%uint63); (8%uint63, 35%uint63); (62%uint63, 43%uint63); (63%uint63, 43%uint63); (18%uint63, 38%uint63); (18%uint63, 39%uint63); (63%uint63, 43%uint63); (19%uint63, 44%uint63); (19%uint63, 55%uint63); (18%uint63, 42%uint63); (18%uint63, 42%uint63); (53%uint63, 40%uint63); (54%uint63, 41%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (19%uint63, 61%uint63); (57%uint63, 41%uint63); (8%uint63, 11%uint63); (59%uint63, 41%uint63); (8%uint63, 11%uint63); (59%uint63, 41%uint63); (19%uint63, 61%uint63); (8%uint63, 29%uint63); (8%uint63, 29%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (12%uint63, 38%uint63); (7%uint63, 11%uint63); (7%uint63, 13%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 16%uint63); (7%uint63, 18%uint63); (6%uint63, 8%uint63); (10%uint63, 14%uint63); (6%uint63, 9%uint63); (10%uint63, 15%uint63); (17%uint63, 38%uint63); (19%uint63, 38%uint63); (10%uint63, 24%uint63); (6%uint63, 20%uint63); (10%uint63, 27%uint63); (6%uint63, 21%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (25%uint63, 38%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (26%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (7%uint63, 31%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (36%uint63, 38%uint63); (52%uint63, 39%uint63); (53%uint63, 40%uint63); (53%uint63, 42%uint63); (7%uint63, 46%uint63); (53%uint63, 49%uint63); (7%uint63, 48%uint63); (7%uint63, 31%uint63); (6%uint63, 44%uint63); (10%uint63, 50%uint63); (6%uint63, 44%uint63); (10%uint63, 51%uint63); (53%uint63, 49%uint63); (45%uint63, 38%uint63); (47%uint63, 38%uint63); (6%uint63, 41%uint63); (6%uint63, 43%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (7%uint63, 48%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 32%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (10%uint63, 38%uint63); (11%uint63, 38%uint63); (12%uint63, 38%uint63); (13%uint63, 38%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (5%uint63, 36%uint63); (35%uint63, 38%uint63); (5%uint63, 37%uint63); (5%uint63, 37%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (6%uint63, 31%uint63); (6%uint63, 31%uint63); (57%uint63, 39%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (4%uint63, 32%uint63); (4%uint63, 32%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (4%uint63, 53%uint63); (6%uint63, 23%uint63); (6%uint63, 23%uint63); (4%uint63, 54%uint63); (60%uint63, 63%uint63); (5%uint63, 59%uint63); (60%uint63, 63%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (7%uint63, 4%uint63); (7%uint63, 5%uint63); (6%uint63, 12%uint63); (6%uint63, 14%uint63); (7%uint63, 13%uint63); (10%uint63, 18%uint63); (7%uint63, 15%uint63); (10%uint63, 19%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (23%uint63, 38%uint63); (25%uint63, 38%uint63); (6%uint63, 22%uint63); (6%uint63, 24%uint63); (7%uint63, 26%uint63); (6%uint63, 28%uint63); (7%uint63, 27%uint63); (6%uint63, 30%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (7%uint63, 29%uint63); (10%uint63, 34%uint63); (7%uint63, 31%uint63); (10%uint63, 34%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (7%uint63, 31%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (57%uint63, 39%uint63); (58%uint63, 40%uint63); (58%uint63, 43%uint63); (6%uint63, 30%uint63); (6%uint63, 30%uint63); (58%uint63, 43%uint63); (41%uint63, 38%uint63); (42%uint63, 38%uint63); (10%uint63, 44%uint63); (10%uint63, 45%uint63); (7%uint63, 46%uint63); (7%uint63, 47%uint63); (42%uint63, 38%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (6%uint63, 48%uint63); (6%uint63, 49%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (58%uint63, 40%uint63); (58%uint63, 40%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 5%uint63); (7%uint63, 11%uint63); (7%uint63, 13%uint63); (9%uint63, 40%uint63); (6%uint63, 3%uint63); (6%uint63, 4%uint63); (6%uint63, 10%uint63); (6%uint63, 12%uint63); (7%uint63, 14%uint63); (8%uint63, 16%uint63); (7%uint63, 15%uint63); (8%uint63, 17%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (24%uint63, 40%uint63); (25%uint63, 40%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 31%uint63); (7%uint63, 33%uint63); (26%uint63, 40%uint63); (27%uint63, 40%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (8%uint63, 30%uint63); (8%uint63, 32%uint63); (35%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (7%uint63, 33%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (38%uint63, 41%uint63); (39%uint63, 45%uint63); (8%uint63, 62%uint63); (7%uint63, 33%uint63); (8%uint63, 63%uint63); (46%uint63, 61%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (8%uint63, 63%uint63); (8%uint63, 63%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 42%uint63); (7%uint63, 44%uint63); (7%uint63, 13%uint63); (47%uint63, 61%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (14%uint63, 3%uint63); (15%uint63, 38%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (14%uint63, 16%uint63); (14%uint63, 17%uint63); (11%uint63, 12%uint63); (11%uint63, 13%uint63); (10%uint63, 4%uint63); (10%uint63, 5%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (10%uint63, 8%uint63); (10%uint63, 9%uint63); (28%uint63, 38%uint63); (29%uint63, 38%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (30%uint63, 38%uint63); (31%uint63, 38%uint63); (14%uint63, 35%uint63); (14%uint63, 35%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (10%uint63, 26%uint63); (10%uint63, 27%uint63); (11%uint63, 25%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 32%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (10%uint63, 40%uint63); (10%uint63, 41%uint63); (62%uint63, 48%uint63); (14%uint63, 55%uint63); (14%uint63, 57%uint63); (43%uint63, 44%uint63); (62%uint63, 48%uint63); (11%uint63, 46%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (11%uint63, 46%uint63); (31%uint63, 38%uint63); (11%uint63, 46%uint63); (31%uint63, 38%uint63); (31%uint63, 38%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (10%uint63, 41%uint63); (11%uint63, 7%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (6%uint63, 18%uint63); (6%uint63, 20%uint63); (11%uint63, 38%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (10%uint63, 24%uint63); (10%uint63, 25%uint63); (5%uint63, 19%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (10%uint63, 26%uint63); (6%uint63, 28%uint63); (10%uint63, 27%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (14%uint63, 38%uint63); (15%uint63, 38%uint63); (16%uint63, 38%uint63); (17%uint63, 38%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (5%uint63, 33%uint63); (6%uint63, 31%uint63); (5%uint63, 33%uint63); (32%uint63, 38%uint63); (34%uint63, 38%uint63); (34%uint63, 38%uint63); (53%uint63, 41%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 42%uint63); (54%uint63, 48%uint63); (5%uint63, 52%uint63); (5%uint63, 52%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (6%uint63, 31%uint63); (5%uint63, 39%uint63); (5%uint63, 40%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (6%uint63, 57%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (18%uint63, 59%uint63); (19%uint63, 60%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (20%uint63, 61%uint63); (21%uint63, 63%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (5%uint63, 34%uint63); (35%uint63, 63%uint63); (36%uint63, 63%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 33%uint63); (36%uint63, 63%uint63); (8%uint63, 33%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 34%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (43%uint63, 44%uint63); (48%uint63, 63%uint63); (49%uint63, 63%uint63); (49%uint63, 63%uint63); (4%uint63, 58%uint63); (4%uint63, 58%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (5%uint63, 34%uint63); (42%uint63, 53%uint63); (42%uint63, 54%uint63); (42%uint63, 55%uint63); (8%uint63, 45%uint63); (42%uint63, 56%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (7%uint63, 8%uint63); (5%uint63, 4%uint63); (7%uint63, 9%uint63); (5%uint63, 6%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (7%uint63, 14%uint63); (7%uint63, 15%uint63); (10%uint63, 18%uint63); (10%uint63, 19%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (5%uint63, 22%uint63); (5%uint63, 24%uint63); (7%uint63, 23%uint63); (10%uint63, 32%uint63); (7%uint63, 25%uint63); (10%uint63, 33%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (10%uint63, 34%uint63); (10%uint63, 34%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (7%uint63, 29%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (7%uint63, 47%uint63); (7%uint63, 48%uint63); (5%uint63, 40%uint63); (5%uint63, 41%uint63); (43%uint63, 55%uint63); (50%uint63, 38%uint63); (51%uint63, 38%uint63); (10%uint63, 45%uint63); (10%uint63, 46%uint63); (51%uint63, 38%uint63); (5%uint63, 31%uint63); (5%uint63, 31%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (43%uint63, 55%uint63); (7%uint63, 62%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 38%uint63); (11%uint63, 39%uint63); (11%uint63, 40%uint63); (11%uint63, 41%uint63); (11%uint63, 42%uint63); (11%uint63, 43%uint63); (11%uint63, 44%uint63); (11%uint63, 44%uint63); (25%uint63, 45%uint63); (26%uint63, 46%uint63); (29%uint63, 46%uint63); (30%uint63, 46%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (31%uint63, 46%uint63); (32%uint63, 46%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 33%uint63); (11%uint63, 34%uint63); (35%uint63, 46%uint63); (37%uint63, 46%uint63); (11%uint63, 36%uint63); (37%uint63, 46%uint63); (11%uint63, 36%uint63); (57%uint63, 47%uint63); (59%uint63, 48%uint63); (60%uint63, 49%uint63); (61%uint63, 50%uint63); (62%uint63, 51%uint63); (63%uint63, 52%uint63); (63%uint63, 52%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (11%uint63, 53%uint63); (30%uint63, 46%uint63); (11%uint63, 54%uint63); (11%uint63, 55%uint63); (11%uint63, 56%uint63); (11%uint63, 58%uint63); (11%uint63, 58%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (15%uint63, 3%uint63); (28%uint63, 4%uint63); (29%uint63, 5%uint63); (55%uint63, 6%uint63); (56%uint63, 16%uint63); (48%uint63, 17%uint63); (49%uint63, 18%uint63); (50%uint63, 19%uint63); (14%uint63, 7%uint63); (14%uint63, 8%uint63); (14%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (56%uint63, 27%uint63); (28%uint63, 24%uint63); (28%uint63, 25%uint63); (28%uint63, 26%uint63); (50%uint63, 46%uint63); (50%uint63, 47%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (29%uint63, 33%uint63); (29%uint63, 34%uint63); (29%uint63, 35%uint63); (56%uint63, 51%uint63); (13%uint63, 22%uint63); (13%uint63, 23%uint63); (50%uint63, 52%uint63); (50%uint63, 53%uint63); (50%uint63, 54%uint63); (55%uint63, 38%uint63); (55%uint63, 39%uint63); (55%uint63, 40%uint63); (50%uint63, 47%uint63); (50%uint63, 47%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (14%uint63, 30%uint63); (14%uint63, 31%uint63); (14%uint63, 32%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (28%uint63, 57%uint63); (28%uint63, 58%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (56%uint63, 51%uint63); (28%uint63, 61%uint63); (28%uint63, 62%uint63); (28%uint63, 63%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (50%uint63, 54%uint63); (50%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (11%uint63, 33%uint63); (11%uint63, 36%uint63); (11%uint63, 38%uint63); (11%uint63, 38%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (44%uint63, 32%uint63); (45%uint63, 32%uint63); (60%uint63, 34%uint63); (61%uint63, 35%uint63); (62%uint63, 40%uint63); (63%uint63, 43%uint63); (13%uint63, 53%uint63); (13%uint63, 54%uint63); (63%uint63, 49%uint63); (13%uint63, 55%uint63); (13%uint63, 56%uint63); (63%uint63, 52%uint63); (47%uint63, 32%uint63); (63%uint63, 52%uint63); (48%uint63, 32%uint63); (13%uint63, 57%uint63); (50%uint63, 32%uint63); (51%uint63, 32%uint63); (13%uint63, 58%uint63); (11%uint63, 37%uint63); (11%uint63, 39%uint63); (51%uint63, 32%uint63); (11%uint63, 41%uint63); (11%uint63, 42%uint63); (13%uint63, 59%uint63); (11%uint63, 46%uint63); (11%uint63, 46%uint63); (13%uint63, 59%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (14%uint63, 4%uint63); (11%uint63, 26%uint63); (11%uint63, 26%uint63); (11%uint63, 26%uint63); (11%uint63, 26%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (17%uint63, 5%uint63); (18%uint63, 6%uint63); (19%uint63, 7%uint63); (20%uint63, 8%uint63); (21%uint63, 9%uint63); (24%uint63, 10%uint63); (24%uint63, 10%uint63); (11%uint63, 15%uint63); (11%uint63, 16%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (22%uint63, 31%uint63); (23%uint63, 32%uint63); (11%uint63, 37%uint63); (11%uint63, 42%uint63); (11%uint63, 42%uint63); (11%uint63, 42%uint63); (11%uint63, 42%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 42%uint63); (33%uint63, 45%uint63); (34%uint63, 46%uint63); (40%uint63, 53%uint63); (41%uint63, 54%uint63); (49%uint63, 38%uint63); (50%uint63, 39%uint63); (13%uint63, 29%uint63); (13%uint63, 30%uint63); (11%uint63, 35%uint63); (11%uint63, 36%uint63); (57%uint63, 46%uint63); (58%uint63, 46%uint63); (63%uint63, 54%uint63); (17%uint63, 43%uint63); (17%uint63, 44%uint63); (11%uint63, 55%uint63); (11%uint63, 56%uint63); (63%uint63, 54%uint63); (18%uint63, 6%uint63); (18%uint63, 6%uint63); (13%uint63, 51%uint63); (13%uint63, 52%uint63); (50%uint63, 39%uint63); (50%uint63, 39%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (50%uint63, 39%uint63); (50%uint63, 39%uint63); (13%uint63, 47%uint63); (13%uint63, 48%uint63); (34%uint63, 46%uint63); (34%uint63, 46%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (58%uint63, 46%uint63); (58%uint63, 46%uint63); (41%uint63, 54%uint63); (41%uint63, 54%uint63); (11%uint63, 56%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_010_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LC_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RC_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LC_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RC_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LD_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RD_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LD_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RD_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LE_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RE_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LE_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RE_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LF_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RF_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RF_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RC_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LC_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RC_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LC_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RD_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LD_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RD_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LD_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_0RE0LG_---1LB_0RD1RA_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_0LE0RG_---1RB_0LD1LA_1RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_0RE0LC_0RG1LA_0RE0RA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RB_0LE0RC_0LG1RA_0LE0LA_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_1RE0LC_1RG0RF_1RE0RA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RB_1LE0RC_1LG0LF_1LE0LA_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE0RD_1RE0RD_1LA0LC_0RG0RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE0LD_1LE0LD_1RA0RC_0LG0LA_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_16 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LC_0LE1LA_1RF1LD_0RD---_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RC_0RE1RA_1LF1RD_0LD---_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_17 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_0RE0LF_---1LF_1LC0RA_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1RD_0LE0RF_---1RF_1RC0LA_0LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_18 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1RD_1RG0RE_1LC---_0LD1LA_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF1LD_1LG0LE_1RC---_0RD1RA_1LA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_19 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_0LE1LE_1RF0LC_0RF1RC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LA0RD_0RE1RE_1LF0RC_0LF1LC_1RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_20 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_0LE1LE_1RF0LC_0RF1RC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LA0RD_0RE1RE_1LF0RC_0LF1LC_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_21 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0RE1LG_0RF0RC_---1RA_0LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0LE1RG_0LF0LC_---1LA_0RA0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_22 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0RD_1RC0LE_1LD0LA_1LD1RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0LD_1LC0RE_1RD0RA_1RD1LA_0LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_23 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LE0LD_1LB1RD_1RF0RE_---1RG_1LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RA_1RE0RD_1RB1LD_1LF0LE_---1LG_1RD0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_24 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LE0LD_1LB1RD_1RF0RE_---1RG_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RA_1RE0RD_1RB1LD_1LF0LE_---1LG_1LD0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_25 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RE0LD_1LA0RA_0RF1RE_---0RG_1LG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RB_0LE0RD_1RA0LA_0LF1LE_---0LG_1RG1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_26 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD0LB_1LD0RE_0RF1RA_0RG0RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD0RB_1RD0LE_0LF1LA_0LG0LD_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_27 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LF0RD_1RF1RE_1RC1RG_1LA0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_0RF0LD_1LF1LE_1LC1LG_1RA0RC_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_28 : ~halts (TM_from_str "1RB0LB_1LC1LD_0RB0LD_1LE1RF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_0LB0RD_1RE1LF_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_29 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_1LE1RF_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_1RE1LF_1LB1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_30 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_1LE1RF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_1RE1LF_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_31 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0LD_1LE1RF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0RD_1RE1LF_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_32 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0LC0RD_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0RC0LD_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_33 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0LC0RF_1RD1LB_1RG0RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0RC0LF_1LD1RB_1LG0LD_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_34 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0LC1RF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0RC1LF_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_35 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RC0LD_1LE0RE_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LC0RD_1RE0LE_1LF1RB_1LG0LF_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_36 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RD0LB_0RA0RE_1RF1RG_0RC1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LD0RB_0LA0LE_1LF1LG_0LC1LE_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_37 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE0RB_0LB0LF_0RA1RC_1RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LE0LB_0RB0RF_0LA1LC_1LE0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_38 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE0RB_0LB0LF_0RA1RF_1RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RD_1LE0LB_0RB0RF_0LA1LF_1LE0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_39 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_40 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LD0RA_0LE1RG_1RF0RC_1RE0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RD0LA_0RE1LG_1LF0LC_1LE0LD_---0RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_41 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD0LB_0RA1RC_0LB0LF_1RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LD0RB_0LA1LC_0RB0RF_1LD0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_42 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD0LB_0RA1RC_1LD0LF_1RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LD0RB_0LA1LC_1RD0RF_1LD0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_43 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0RD_1RC1LE_0LB0LC_0RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0LD_1LC1RE_0RB0RC_0LA0LG_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_44 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0RD_1RC1LE_0LB0LC_0RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0LD_1LC1RE_0RB0RC_0LA1LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_45 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LB_0RA1RE_1RD0RG_0LB0LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RB_0LA1LE_1LD0LG_0RB0RE_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_46 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LB_1RF1RE_0RD---_0RA0RG_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RB_1LF1LE_0LD---_0LA0LG_0RC1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_47 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LB_1RF1RE_0RD---_0RA0RG_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RB_1LF1LE_0LD---_0LA0LG_0RC1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_48 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RF1RD_0RE0LE_---1LC_1RG0RC_1LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LF1LD_0LE0RE_---1RC_1LG0LC_1RA1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_49 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RG0RD_1RC1RE_0LB---_0LB0LC_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LG0LD_1LC1LE_0RB---_0RB0RC_0LA1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_50 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RA0LD_1RE0RB_1RF---_0RC0RE_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LA0RD_1LE0LB_1LF---_0LC0LE_0RD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_51 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RA0LD_1RE1LG_1RF---_0RC0RE_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LA0RD_1LE1RG_1LF---_0LC0LE_0RD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_52 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_1RF1RE_0RD---_0RA1RD_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LD0RB_1LF1LE_0LD---_0LA1LD_0LA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_53 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_1RF1RE_0RD---_0RA1RD_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LD0RB_1LF1LE_0LD---_0LA1LD_0LC0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_54 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE1RD_0RC1LA_0RA1RF_1RE---_0RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LE1LD_0LC1RA_0LA1LF_1LE---_0LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_55 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE1RD_1RG1LA_0LC1RF_0RD---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LE1LD_1LG1RA_0RC1LF_0LD---_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_56 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RF0RD_1RC0LE_0LC---_1LA1RD_0LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LF0LD_1LC0RE_0RC---_1RA1LD_0RA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_57 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RF0RD_1RC0LE_0LC---_1LA1RD_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LF0LD_1LC0RE_0RC---_1RA1LD_0RA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_58 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RF0RD_1RC0LE_0LC---_1LA1RD_1RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LF0LD_1LC0RE_0RC---_1RA1LD_1LB0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_59 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LF0LD_0RE0RF_1LB---_1RG0RA_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LA_1RF0RD_0LE0LF_1RB---_1LG0LA_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_60 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LD0LC_1LA1LE_0RC1RF_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LC_0RD0RC_1RA1RE_0LC1LF_1LB0LG_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_61 : ~halts (TM_from_str "1RB0LB_1LC1RC_1LF1RD_1RF1LE_1LB0LD_1LD0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LC_1RF1LD_1LF1RE_1RB0RD_1RD0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_62 : ~halts (TM_from_str "1RB0LB_1LC1RC_1RA0LD_1RE1LF_1RB0RG_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LC_1LA0RD_1LE1RF_1LB0LG_1LG0RC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_63 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LE_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_64 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_0LB0LC_0LF0RF_1RE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_0RB0RC_0RF0LF_1LE0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_65 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LD_1LA0LA_0RB0RF_---1RG_1LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RD_1RA0RA_0LB0LF_---1LG_1RE1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_66 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA0LD_1LC0LG_1RF---_1RD0RD_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA0RD_1RC0RG_1LF---_1LD0LD_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_67 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD1LB_1RE0RA_0LA1RF_---0LD_0RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1RD1RB_1LE0LA_0RA1LF_---0RD_0LD1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_68 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD1LB_1RE0RA_1LA1RF_---0LD_0RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1RD1RB_1LE0LA_1RA1LF_---0RD_0LD1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_69 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RA0LD_1RE1LG_1RF---_0RC0RE_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LA0RD_1LE1RG_1LF---_0LC0LE_0RD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_70 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_---0RE_1RC1RF_0RA1RG_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_---0LE_1LC1LF_0LA1LG_1RD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_71 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0RD_1RC1LE_0LB0LC_0RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0LD_1LC1RE_0RB0RC_0LA0LG_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_72 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0RD_1RC1LE_0LB0LC_0RA1RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0LD_1LC1RE_0RB0RC_0LA1LC_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_73 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0LA0LA_1RF0LG_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0RA0RA_1LF0RG_1LB1LG_0LB---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_74 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0LA0LA_1RF1RC_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0RA0RA_1LF1LC_1LB1LG_0LB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_75 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0RA0LA_1RF0LG_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0LA0RA_1LF0RG_1LB1LG_0LB---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_76 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0RA0LA_1RF1RC_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0LA0RA_1LF1LC_1LB1LG_0LB---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_77 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0RD0LA_1RF0LG_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0LD0RA_1LF0RG_1LB1LG_0LB---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_78 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_0RD0LA_1RF1RC_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_0LD0RA_1LF1LC_1LB1LG_0LB---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_79 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_1RC0LA_1RF0LG_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_1LC0RA_1LF0RG_1LB1LG_0LB---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_80 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_1RC0LA_1RF1RC_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_1LC0RA_1LF1LC_1LB1LG_0LB---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_81 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD0RE_1RE0LA_1RF1RC_1RB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD0LE_1LE0RA_1LF1LC_1LB1LG_0LB---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_82 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LB1RE_1LF1LB_0RD---_1RG1RA_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RD_0RB1LE_1RF1RB_0LD---_1LG1LA_1RA0LF") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_83 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RF_1RA0LE_1LC0LC_0LE1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LF_1LA0RE_1RC0RC_0RE1LG_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_84 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RF_1RA0LE_1LC0LC_1LG1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LF_1LA0RE_1RC0RC_1RG1LG_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_85 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RF_0LB1RE_1LF---_1RG0LA_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LF_0RB1LE_1RF---_1LG0RA_1LC1LF") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_86 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1RF_1RG1RA_1LD1LB_0RE---_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD1LF_1LG1LA_1RD1RB_0LE---_1RA0LD") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_87 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD---_0RE1RA_1LE0LB_1RE0LG_0LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD---_0LE1LA_1RE0RB_1LE0RG_0RB0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_88 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD---_0RE1RA_1LE0LB_1RE0LG_1LD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD---_0LE1LA_1RE0RB_1LE0RG_1RD0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_89 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RA_1RE0RD_1LB0RG_0LE1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LA_1LE0LD_1RB0LG_0RE1RA_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_90 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RA_1RE0RD_1LB1RG_0LE1LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LA_1LE0LD_1RB1LG_0RE1RA_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_91 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1LE0RC_1RF0LG_0LE1RD_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1RE0LC_1LF0RG_0RE1LD_1RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_92 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LF_0RB0LD_0LA0LE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LG_1RE1RF_0LB0RD_0RA0RE_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_93 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD1RG_1LE1LF_0RB0LD_0LA0LE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD1LG_1RE1RF_0LB0RD_0RA0RE_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_010_94 : ~halts (TM_from_str "1RB0LB_1RC0RC_1RD1RB_1LE1RF_1RC1LF_0LA0RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LC_1LD1LB_1RE1LF_1LC1RF_0RA0LG_---0RD") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_95 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB---_1RA0LE_1LE1LF_0LG1LA_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LD_1RB---_1LA0RE_1RE1RF_0RG1RA_1LD1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_010_96 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB---_1RA0LE_1LF1LA_0LG1LE_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LD_1RB---_1LA0RE_1RF1RA_0RG1RE_1LD1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_010_97 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD---_1RA0LE_1LF1LA_0LG1LE_1RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD---_1LA0RE_1RF1RA_0RG1RE_1LG1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_98 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD1RE_1RF0LC_1LA0RG_---1RB_1RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD1LE_1LF0RC_1RA0LG_---1LB_1LE1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_010_99 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RF1RA_0RA1RG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LF1LA_0LA1LG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
