(* FAR7_029.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 29/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 4%uint63); (13%uint63, 5%uint63); (14%uint63, 6%uint63); (15%uint63, 8%uint63); (7%uint63, 28%uint63); (17%uint63, 12%uint63); (7%uint63, 29%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (19%uint63, 16%uint63); (7%uint63, 32%uint63); (7%uint63, 40%uint63); (7%uint63, 43%uint63); (24%uint63, 18%uint63); (7%uint63, 51%uint63); (24%uint63, 18%uint63); (7%uint63, 55%uint63); (10%uint63, 33%uint63); (10%uint63, 34%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (7%uint63, 55%uint63); (10%uint63, 37%uint63); (10%uint63, 44%uint63); (10%uint63, 47%uint63); (9%uint63, 20%uint63); (9%uint63, 21%uint63); (9%uint63, 22%uint63); (9%uint63, 23%uint63); (9%uint63, 25%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (14%uint63, 56%uint63); (14%uint63, 57%uint63); (9%uint63, 26%uint63); (14%uint63, 58%uint63); (14%uint63, 59%uint63); (9%uint63, 27%uint63); (11%uint63, 54%uint63); (10%uint63, 47%uint63); (14%uint63, 59%uint63); (11%uint63, 54%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 41%uint63); (9%uint63, 45%uint63); (13%uint63, 42%uint63); (13%uint63, 46%uint63); (13%uint63, 46%uint63); (9%uint63, 45%uint63); (15%uint63, 60%uint63); (15%uint63, 61%uint63); (15%uint63, 62%uint63); (15%uint63, 62%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (19%uint63, 16%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (18%uint63, 2%uint63); (22%uint63, 30%uint63); (48%uint63, 12%uint63); (49%uint63, 13%uint63); (50%uint63, 14%uint63); (52%uint63, 15%uint63); (55%uint63, 16%uint63); (56%uint63, 19%uint63); (56%uint63, 20%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (25%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (17%uint63, 3%uint63); (17%uint63, 4%uint63); (28%uint63, 36%uint63); (29%uint63, 37%uint63); (29%uint63, 37%uint63); (17%uint63, 5%uint63); (17%uint63, 6%uint63); (17%uint63, 7%uint63); (17%uint63, 8%uint63); (17%uint63, 9%uint63); (17%uint63, 10%uint63); (17%uint63, 11%uint63); (17%uint63, 11%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (22%uint63, 30%uint63); (49%uint63, 57%uint63); (49%uint63, 58%uint63); (49%uint63, 59%uint63); (49%uint63, 60%uint63); (49%uint63, 61%uint63); (49%uint63, 62%uint63); (49%uint63, 62%uint63); (56%uint63, 21%uint63); (17%uint63, 45%uint63); (17%uint63, 45%uint63); (17%uint63, 38%uint63); (17%uint63, 39%uint63); (17%uint63, 40%uint63); (46%uint63, 35%uint63); (17%uint63, 41%uint63); (47%uint63, 35%uint63); (47%uint63, 35%uint63); (17%uint63, 42%uint63); (17%uint63, 43%uint63); (24%uint63, 32%uint63); (24%uint63, 32%uint63); (24%uint63, 32%uint63); (24%uint63, 32%uint63); (24%uint63, 32%uint63); (24%uint63, 32%uint63); (55%uint63, 51%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 22%uint63); (3%uint63, 21%uint63); (6%uint63, 46%uint63); (7%uint63, 46%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (9%uint63, 46%uint63); (5%uint63, 30%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (5%uint63, 34%uint63); (5%uint63, 38%uint63); (16%uint63, 46%uint63); (20%uint63, 46%uint63); (20%uint63, 46%uint63); (5%uint63, 38%uint63); (4%uint63, 39%uint63); (53%uint63, 23%uint63); (8%uint63, 47%uint63); (53%uint63, 27%uint63); (53%uint63, 28%uint63); (53%uint63, 29%uint63); (10%uint63, 47%uint63); (11%uint63, 47%uint63); (12%uint63, 47%uint63); (53%uint63, 31%uint63); (17%uint63, 47%uint63); (53%uint63, 35%uint63); (53%uint63, 36%uint63); (53%uint63, 37%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (19%uint63, 47%uint63); (53%uint63, 37%uint63); (41%uint63, 40%uint63); (42%uint63, 40%uint63); (43%uint63, 46%uint63); (44%uint63, 46%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (51%uint63, 40%uint63); (53%uint63, 50%uint63); (41%uint63, 45%uint63); (49%uint63, 46%uint63); (5%uint63, 30%uint63); (48%uint63, 47%uint63); (52%uint63, 46%uint63); (5%uint63, 62%uint63); (6%uint63, 57%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (53%uint63, 63%uint63); (5%uint63, 38%uint63); (51%uint63, 40%uint63); (51%uint63, 40%uint63); (51%uint63, 40%uint63); (53%uint63, 29%uint63); (48%uint63, 47%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (22%uint63, 5%uint63); (8%uint63, 4%uint63); (9%uint63, 6%uint63); (7%uint63, 39%uint63); (10%uint63, 12%uint63); (24%uint63, 47%uint63); (27%uint63, 48%uint63); (29%uint63, 49%uint63); (31%uint63, 50%uint63); (33%uint63, 51%uint63); (11%uint63, 14%uint63); (36%uint63, 52%uint63); (13%uint63, 15%uint63); (16%uint63, 17%uint63); (37%uint63, 53%uint63); (18%uint63, 19%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (7%uint63, 40%uint63); (22%uint63, 25%uint63); (7%uint63, 41%uint63); (7%uint63, 42%uint63); (22%uint63, 26%uint63); (7%uint63, 43%uint63); (22%uint63, 28%uint63); (7%uint63, 44%uint63); (22%uint63, 30%uint63); (7%uint63, 45%uint63); (22%uint63, 32%uint63); (7%uint63, 46%uint63); (7%uint63, 46%uint63); (22%uint63, 34%uint63); (22%uint63, 35%uint63); (22%uint63, 35%uint63); (8%uint63, 55%uint63); (8%uint63, 56%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (8%uint63, 61%uint63); (8%uint63, 61%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (10%uint63, 12%uint63); (10%uint63, 12%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (11%uint63, 7%uint63); (19%uint63, 10%uint63); (21%uint63, 12%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (13%uint63, 14%uint63); (30%uint63, 15%uint63); (31%uint63, 17%uint63); (11%uint63, 16%uint63); (5%uint63, 8%uint63); (11%uint63, 18%uint63); (5%uint63, 9%uint63); (37%uint63, 22%uint63); (11%uint63, 29%uint63); (26%uint63, 51%uint63); (11%uint63, 33%uint63); (32%uint63, 51%uint63); (5%uint63, 27%uint63); (57%uint63, 41%uint63); (5%uint63, 28%uint63); (40%uint63, 38%uint63); (56%uint63, 43%uint63); (61%uint63, 44%uint63); (62%uint63, 46%uint63); (5%uint63, 23%uint63); (21%uint63, 58%uint63); (21%uint63, 63%uint63); (42%uint63, 51%uint63); (5%uint63, 34%uint63); (5%uint63, 35%uint63); (5%uint63, 25%uint63); (45%uint63, 51%uint63); (21%uint63, 63%uint63); (21%uint63, 63%uint63); (62%uint63, 53%uint63); (5%uint63, 20%uint63); (40%uint63, 49%uint63); (62%uint63, 60%uint63); (5%uint63, 24%uint63); (11%uint63, 55%uint63); (5%uint63, 36%uint63); (11%uint63, 33%uint63); (11%uint63, 55%uint63); (5%uint63, 39%uint63); (11%uint63, 33%uint63); (61%uint63, 44%uint63); (61%uint63, 44%uint63); (40%uint63, 49%uint63); (61%uint63, 44%uint63); (37%uint63, 22%uint63); (61%uint63, 44%uint63); (11%uint63, 33%uint63); (62%uint63, 60%uint63); (45%uint63, 51%uint63); (5%uint63, 35%uint63); (5%uint63, 59%uint63); (11%uint63, 18%uint63); (21%uint63, 63%uint63); (11%uint63, 33%uint63); (5%uint63, 59%uint63); (5%uint63, 35%uint63); (11%uint63, 18%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (15%uint63, 3%uint63); (28%uint63, 4%uint63); (29%uint63, 5%uint63); (55%uint63, 6%uint63); (56%uint63, 16%uint63); (48%uint63, 17%uint63); (49%uint63, 18%uint63); (50%uint63, 19%uint63); (14%uint63, 7%uint63); (14%uint63, 8%uint63); (14%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (56%uint63, 27%uint63); (28%uint63, 24%uint63); (28%uint63, 25%uint63); (28%uint63, 26%uint63); (50%uint63, 46%uint63); (50%uint63, 47%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (29%uint63, 33%uint63); (29%uint63, 34%uint63); (29%uint63, 35%uint63); (56%uint63, 51%uint63); (13%uint63, 22%uint63); (13%uint63, 23%uint63); (50%uint63, 52%uint63); (50%uint63, 53%uint63); (50%uint63, 54%uint63); (55%uint63, 38%uint63); (55%uint63, 39%uint63); (55%uint63, 40%uint63); (50%uint63, 47%uint63); (50%uint63, 47%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (14%uint63, 30%uint63); (14%uint63, 31%uint63); (14%uint63, 32%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (28%uint63, 57%uint63); (28%uint63, 58%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (56%uint63, 51%uint63); (28%uint63, 61%uint63); (28%uint63, 62%uint63); (28%uint63, 63%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (50%uint63, 54%uint63); (50%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (39%uint63, 7%uint63); (3%uint63, 5%uint63); (3%uint63, 6%uint63); (8%uint63, 37%uint63); (9%uint63, 38%uint63); (40%uint63, 53%uint63); (3%uint63, 14%uint63); (3%uint63, 15%uint63); (16%uint63, 38%uint63); (45%uint63, 54%uint63); (46%uint63, 55%uint63); (17%uint63, 38%uint63); (58%uint63, 41%uint63); (59%uint63, 42%uint63); (3%uint63, 20%uint63); (3%uint63, 22%uint63); (48%uint63, 56%uint63); (50%uint63, 57%uint63); (62%uint63, 43%uint63); (25%uint63, 38%uint63); (63%uint63, 44%uint63); (26%uint63, 38%uint63); (51%uint63, 60%uint63); (3%uint63, 28%uint63); (3%uint63, 30%uint63); (52%uint63, 61%uint63); (63%uint63, 47%uint63); (32%uint63, 38%uint63); (63%uint63, 49%uint63); (33%uint63, 38%uint63); (3%uint63, 35%uint63); (3%uint63, 35%uint63); (52%uint63, 61%uint63); (63%uint63, 49%uint63); (33%uint63, 38%uint63); (39%uint63, 11%uint63); (39%uint63, 12%uint63); (3%uint63, 10%uint63); (3%uint63, 13%uint63); (39%uint63, 18%uint63); (39%uint63, 19%uint63); (39%uint63, 24%uint63); (39%uint63, 27%uint63); (3%uint63, 21%uint63); (3%uint63, 23%uint63); (39%uint63, 34%uint63); (3%uint63, 29%uint63); (39%uint63, 34%uint63); (3%uint63, 31%uint63); (3%uint63, 36%uint63); (3%uint63, 36%uint63); (40%uint63, 53%uint63); (40%uint63, 53%uint63); (40%uint63, 53%uint63); (40%uint63, 53%uint63); (40%uint63, 53%uint63); (3%uint63, 15%uint63); (3%uint63, 15%uint63); (40%uint63, 53%uint63); (40%uint63, 53%uint63); (3%uint63, 15%uint63); (3%uint63, 15%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 5%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (9%uint63, 40%uint63); (6%uint63, 3%uint63); (6%uint63, 4%uint63); (6%uint63, 10%uint63); (6%uint63, 13%uint63); (7%uint63, 14%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (7%uint63, 15%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (24%uint63, 40%uint63); (25%uint63, 40%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 31%uint63); (7%uint63, 33%uint63); (26%uint63, 40%uint63); (27%uint63, 40%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (8%uint63, 30%uint63); (8%uint63, 32%uint63); (35%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (7%uint63, 33%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (38%uint63, 41%uint63); (39%uint63, 45%uint63); (8%uint63, 62%uint63); (7%uint63, 33%uint63); (8%uint63, 63%uint63); (46%uint63, 61%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (8%uint63, 63%uint63); (8%uint63, 63%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 42%uint63); (7%uint63, 44%uint63); (7%uint63, 12%uint63); (47%uint63, 61%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (13%uint63, 38%uint63); (12%uint63, 24%uint63); (12%uint63, 26%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 14%uint63); (11%uint63, 15%uint63); (10%uint63, 6%uint63); (10%uint63, 7%uint63); (10%uint63, 8%uint63); (10%uint63, 9%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (10%uint63, 25%uint63); (10%uint63, 27%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (10%uint63, 28%uint63); (10%uint63, 29%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (16%uint63, 38%uint63); (11%uint63, 18%uint63); (17%uint63, 38%uint63); (11%uint63, 19%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (11%uint63, 23%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 32%uint63); (13%uint63, 39%uint63); (13%uint63, 43%uint63); (10%uint63, 29%uint63); (10%uint63, 29%uint63); (11%uint63, 63%uint63); (13%uint63, 46%uint63); (11%uint63, 63%uint63); (12%uint63, 26%uint63); (13%uint63, 46%uint63); (12%uint63, 26%uint63); (12%uint63, 26%uint63); (12%uint63, 26%uint63); (12%uint63, 26%uint63); (12%uint63, 26%uint63); (13%uint63, 43%uint63); (13%uint63, 43%uint63); (13%uint63, 43%uint63); (13%uint63, 43%uint63); (13%uint63, 43%uint63); (13%uint63, 46%uint63); (13%uint63, 46%uint63); (13%uint63, 46%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (12%uint63, 31%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (10%uint63, 5%uint63); (6%uint63, 34%uint63); (9%uint63, 34%uint63); (11%uint63, 34%uint63); (7%uint63, 45%uint63); (31%uint63, 8%uint63); (12%uint63, 34%uint63); (13%uint63, 46%uint63); (32%uint63, 58%uint63); (15%uint63, 47%uint63); (16%uint63, 48%uint63); (36%uint63, 14%uint63); (17%uint63, 34%uint63); (37%uint63, 18%uint63); (38%uint63, 19%uint63); (22%uint63, 48%uint63); (20%uint63, 34%uint63); (21%uint63, 34%uint63); (24%uint63, 48%uint63); (25%uint63, 48%uint63); (42%uint63, 23%uint63); (26%uint63, 34%uint63); (53%uint63, 27%uint63); (54%uint63, 28%uint63); (29%uint63, 48%uint63); (30%uint63, 34%uint63); (30%uint63, 34%uint63); (54%uint63, 28%uint63); (29%uint63, 48%uint63); (33%uint63, 58%uint63); (32%uint63, 59%uint63); (32%uint63, 60%uint63); (43%uint63, 49%uint63); (32%uint63, 60%uint63); (35%uint63, 58%uint63); (39%uint63, 58%uint63); (40%uint63, 58%uint63); (32%uint63, 60%uint63); (32%uint63, 60%uint63); (31%uint63, 51%uint63); (44%uint63, 58%uint63); (41%uint63, 45%uint63); (32%uint63, 60%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (57%uint63, 52%uint63); (32%uint63, 60%uint63); (12%uint63, 34%uint63); (62%uint63, 55%uint63); (50%uint63, 58%uint63); (50%uint63, 58%uint63); (62%uint63, 56%uint63); (62%uint63, 61%uint63); (41%uint63, 45%uint63); (11%uint63, 34%uint63); (11%uint63, 34%uint63); (11%uint63, 34%uint63); (62%uint63, 63%uint63); (41%uint63, 45%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (10%uint63, 5%uint63); (6%uint63, 36%uint63); (9%uint63, 36%uint63); (11%uint63, 36%uint63); (7%uint63, 47%uint63); (33%uint63, 8%uint63); (12%uint63, 36%uint63); (13%uint63, 48%uint63); (31%uint63, 55%uint63); (15%uint63, 49%uint63); (16%uint63, 50%uint63); (35%uint63, 14%uint63); (19%uint63, 36%uint63); (37%uint63, 17%uint63); (38%uint63, 18%uint63); (22%uint63, 36%uint63); (23%uint63, 36%uint63); (20%uint63, 50%uint63); (42%uint63, 21%uint63); (28%uint63, 36%uint63); (24%uint63, 50%uint63); (25%uint63, 50%uint63); (45%uint63, 26%uint63); (46%uint63, 27%uint63); (30%uint63, 36%uint63); (30%uint63, 36%uint63); (29%uint63, 50%uint63); (46%uint63, 27%uint63); (29%uint63, 50%uint63); (31%uint63, 56%uint63); (31%uint63, 57%uint63); (32%uint63, 55%uint63); (31%uint63, 57%uint63); (34%uint63, 55%uint63); (52%uint63, 53%uint63); (39%uint63, 55%uint63); (40%uint63, 55%uint63); (31%uint63, 57%uint63); (31%uint63, 57%uint63); (33%uint63, 44%uint63); (43%uint63, 55%uint63); (31%uint63, 57%uint63); (12%uint63, 36%uint63); (51%uint63, 55%uint63); (51%uint63, 55%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (31%uint63, 57%uint63); (41%uint63, 47%uint63); (52%uint63, 54%uint63); (52%uint63, 59%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63); (33%uint63, 44%uint63); (52%uint63, 61%uint63); (33%uint63, 44%uint63); (52%uint63, 63%uint63); (33%uint63, 44%uint63); (52%uint63, 63%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_029_00 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD1LB_1LA0RE_---1RF_0RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LG_1LD1RB_1RA0LE_---1LF_0LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_01 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD1LB_1RA0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LG_1LD1RB_1LA0LE_---1LF_1LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_02 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD1LB_1RG0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LG_1LD1RB_1LG0LE_---1LF_1LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_03 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RF1LD_1LE0LE_1LC0RC_---0RA_1LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LG_1LF1RD_1RE0RE_1RC0LC_---0LA_1RG1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_04 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LE_1RE0RD_1RF0RA_1LG0RD_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RE_1LE0LD_1LF0LA_1RG0LD_0RA1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_05 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LF_1LG0RE_1RF0RE_1RD0RA_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RF_1RG0LE_1LF0LE_1LD0LA_0RA1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RC_1RE0LB_1RF0RA_1LG0RF_0LA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LC_1LE0RB_1LF0LA_1RG0LF_0RA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_07 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RE_0LE1RG_1LF1RC_0LA1LE_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LE_0RE1LG_1RF1LC_0RA1RE_0RC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_08 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RG_1RE0RF_1LF1RB_0LA1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LG_1LE0LF_1RF1LB_0RA1RG_0RF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RG_1RE1LB_1LF1RB_0LA1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LG_1LE1RB_1RF1LB_0RA1RG_0RF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_10 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RG_1RE1RB_1LF0RF_0LA1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LG_1LE1LB_1RF0LF_0RA1RG_0RF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_11 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RG_1RE1RB_1LF1RB_0LA1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LG_1LE1LB_1RF1LB_0RA1RG_0RF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_12 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LG_1LF0RE_1RA0RD_0LA1RC_0LF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0RG_1RF0LE_1LA0LD_0RA1LC_0RF1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_13 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_1LE0RA_0LA1LF_1LC0RG_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_1RE0LA_0RA1RF_1RC0LG_0RD1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_14 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_1LE0RA_0LA1LF_1LC1LE_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_1RE0LA_0RA1RF_1RC1RE_0RD1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_15 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_1LE0RA_0LA1LF_1LC1LE_0LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_1RE0LA_0RA1RF_1RC1RE_0RD1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_16 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG0LD_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG0RD_1RC0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_17 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG0LD_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG0RD_1RC1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_18 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG1RF_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG1LF_1RC0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_19 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG1RG_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG1LG_1RC0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_20 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RG_1LE0RA_0LA1LF_1LC0RG_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LG_1RE0LA_0RA1RF_1RC0LG_0RD1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RG_1LE0RA_0LA1LF_1LC1LE_0LD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LG_1RE0LA_0RA1RF_1RC1RE_0RD1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_22 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RA_1LG1RE_1RA0RF_1LD---_0LE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD0LA_1RG1LE_1LA0LF_1RD---_0RE1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_1LE0RE_0LF---_1LA0LD_0RF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LA_1RE0LE_0RF---_1RA0RD_0LF0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_1RF0LE_0RB0LC_0RG0LF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_1LF0RE_0LB0RC_0LG0RF_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_25 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LB0LE_1LB1LF_0LD0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RB0RE_1RB1RF_0RD0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_26 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LB0LE_1LB1LF_0LD0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RB0RE_1RB1RF_0RD0RD_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_27 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LB0LE_1LB1LF_0LD0RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RB0RE_1RB1RF_0RD0LE_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_28 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LB0LE_1LB1LF_0LD0RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RB0RE_1RB1RF_0RD0LE_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_29 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LB0LE_1LB1LF_1RE0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RB0RE_1RB1RF_1LE0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_30 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_1RE0LE_1LB1LF_0LD0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_1LE0RE_1RB1RF_0RD0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_31 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_1RE0LE_1LB1LF_0LD0RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_1LE0RE_1RB1RF_0RD0LE_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_32 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_1RE0LE_1LB1LF_1RE0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_1LE0RE_1RB1RF_1LE0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_33 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LE_1LE1RF_0LA1LC_1RB---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RE_1RE1LF_0RA1RC_1LB---_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_34 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LE_1LE1RF_0LA1LC_1RB---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RE_1RE1LF_0RA1RC_1LB---_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_35 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1LE_1LC1RF_1LA1LD_---0LB_1LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1RE_1RC1LF_1RA1RD_---0RB_1RB1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_36 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1LF_0LE0LD_1LB1LD_---1RG_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1RF_0RE0RD_1RB1RD_---1LG_0RC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_37 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RA_---0LE_0LC1LF_1RB0LF_1LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LA_---0RE_0RC1RF_1LB0RF_1RB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_38 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RE_1LE---_1LA1LF_1RA0LC_1RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LE_1RE---_1RA1RF_1LA0RC_1LA1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_39 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RA_1LE0RF_1LD---_0LA0LF_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LC_0LD0LA_1RE0LF_1RD---_0RA0RF_1RF1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_40 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0LA_1LE0RF_1LA1LD_---1RB_1LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0RA_1RE0LF_1RA1RD_---1LB_1RD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_41 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB0RA_1RE---_1RF1RB_1LA0RC_1LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB0LA_1LE---_1LF1LB_1RA0LC_1RC0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_42 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD0LF_0LA0RE_1RF---_1LG0RA_1LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD0RF_0RA0LE_1LF---_1RG0LA_1RC0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_43 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD0RA_1LF1RE_0RC---_0LB0LA_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD0LA_1RF1LE_0LC---_0RB0RA_0RC0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_44 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD1LA_0LE1RE_1RF---_1LC1RA_0LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD1RA_0RE1LE_1LF---_1RC1LA_0RC1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_45 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LB_0LA1LD_1RF---_0RD1RA_1LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RB_0RA1RD_1LF---_0LD1LA_1RF0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_46 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RE_1LE1LC_0LA0RB_1RG---_0LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LE_1RE1RC_0RA0LB_1LG---_0RE0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_47 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0LB_0LE1RG_1LF---_0RA0LC_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0RB_0RE1LG_1RF---_0LA0RC_1RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_48 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RE_0LA1LC_---0RB_1LC1LA_1LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LE_0RA1RC_---0LB_1RC1RA_1RA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_49 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA0LD_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA0RD_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_50 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA0LD_0RB---_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA0RD_0LB---_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_51 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA0RD_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA0LD_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_52 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA0RE_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA0LE_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_53 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA0RG_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA0LG_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_54 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1LA_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1RA_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_55 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1LD_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1RD_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_56 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1LD_0RB---_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1RD_0LB---_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_57 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1RC_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1LC_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_58 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1RE_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1LE_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_59 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1LA1RF_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1RA1LF_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_60 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_0LE0LD_1RD1LA_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_0RE0RD_1LD1RA_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_61 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_1LA0LE_0LD0LE_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_1RA0RE_0RD0RE_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_62 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_1LA0LE_0LD0LE_0RB---_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_1RA0RE_0RD0RE_0LB---_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_63 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_1LA0LE_0LD1RE_0RB---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_1RA0RE_0RD1LE_0LB---_0RB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_64 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RG_1LA0LE_0LD1RE_0RB---_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LG_1RA0RE_0RD1LE_0LB---_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_65 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0LE_0LE0LC_1RF1LD_1RA---_0RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0RE_0RE0RC_1LF1RD_1LA---_0LC0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_66 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RG_0RE0RA_0LF1RF_1LG---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LG_0LE0LA_0RF1LF_1RG---_0RA0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_67 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD1RB_0RE0RA_0LF1RF_1LG---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD1LB_0LE0LA_0RF1LF_1RG---_0RA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_68 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LC1LD_1RE1LA_1RF0RE_1RA---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1RC_1RC1RD_1LE1RA_1LF0LE_1LA---_0RA0RD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_69 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RF_0RC1LE_0LG0LA_---1RA_0RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD0LF_0LC1RE_0RG0RA_---1LA_0LB0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_70 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD0LF_1RE1RG_0LB---_1RG1LA_0RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1RC_1LD0RF_1LE1LG_0RB---_1LG1RA_0LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_71 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RD_1RG0RE_1LF---_1LA0LF_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LD_1LG0LE_1RF---_1RA0RF_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_72 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RA_0LE1RF_1RC0LD_1LA---_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LA_0RE1LF_1LC0RD_1RA---_1LB0RE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_73 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RA_0LE1RF_1RC0LD_1LA---_1RE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LA_0RE1LF_1LC0RD_1RA---_1LE0RE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_74 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RC_0RE0RB_0LF1RF_1LG---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LC_0LE0LB_0RF1LF_1RG---_0RA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_75 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0LD_1RE0RA_1LF---_0RG1LF_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD0RD_1LE0LA_1RF---_0LG1RF_1RA1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_76 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0LD_1RE0RA_1LF---_1RD1LF_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD0RD_1LE0LA_1RF---_1LD1RF_1RA1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_77 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0RF_0RE---_1LF0RA_0LA1LF_1LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LD_0RB0LF_0LE---_1RF0LA_0RA1RF_1RA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_78 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LE0LD_0RF1LC_1RD1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RE0RD_0LF1RC_1LD1LE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_79 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LD_0LA0LE_---1LA_1RA0RD_0RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RD_0RA0RE_---1RA_1LA0LD_0LC0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_80 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD0RF_0RE1LD_---0LF_1LA1RD_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD0LF_0LE1RD_---0RF_1RA1LD_1LC0LB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_81 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD---_0LE0LD_1LF0RF_1LA0RA_1LE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD---_0RE0RD_1RF0LF_1RA0LA_1RE0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_82 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD0LD_1LE0RA_0RE0LF_1RC0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD0RD_1RE0LA_0LE0RF_1LC0RC_0LC---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_83 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD0LD_1LE0RA_1RD0LF_1RC0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD0RD_1RE0LA_1LD0RF_1LC0RC_0LC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_84 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD0LD_1LE0RA_1RD0LF_1RE0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD0RD_1RE0LA_1LD0RF_1LE0RC_0LC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_85 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LF0LD_0RE0LB_1LB1RG_1LA0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0RE_1RF0RD_0LE0RB_1RB1LG_1RA0LD_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_86 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE1LD_0LB1LB_1RF1RA_0RG0LD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE1RD_0RB1RB_1LF1LA_0LG0RD_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_029_87 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE1LD_0LB1LB_1RF1RA_1RG0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE1RD_0RB1RB_1LF1LA_1LG0RD_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_88 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LB1RD_1LE0RF_1RA0LD_0LB0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LD_0RB1LD_1RE0LF_1LA0RD_0RB0LG_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_89 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD0LD_1LA0LB_0RF0RG_1RA1RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD0RD_1RA0RB_0LF0LG_1LA1LC_0RD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_029_90 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD0LD_1LA0LB_0RF1LA_1RA1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD0RD_1RA0RB_0LF1RA_1LA1LG_1RD---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_91 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RD1LC_1LF1LE_0LB1LD_1RG0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC0LF_1LD1RC_1RF1RE_0RB1RD_1LG0RD_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_92 : ~halts (TM_from_str "1RB0RA_0LC1LC_1RF1LD_1LE0LD_1LB0RG_1RA0RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1RC_1LF1RD_1RE0RD_1RB0LG_1LA0LE_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_93 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RD1RC_0LE1RG_---0LF_1RA1LB_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1RG_1LD1LC_0RE1LG_---0RF_1LA1RB_1RA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_029_94 : ~halts (TM_from_str "1RB0RA_0LC1RC_1LA0LD_1LE0LF_1RF0LC_1LC1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LC_1RA0RD_1RE0RF_1LF0RC_1RC1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_95 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LA1LC_1RF1LE_0LB1LD_0RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LD_1RA1RC_1LF1RE_0RB1RD_0LG0RD_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_96 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LA1LC_1RF1LE_0LB1LD_1RG0LD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LD_1RA1RC_1LF1RE_0RB1RD_1LG0RD_---1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_97 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LA1LC_1RF1LE_1LB0LE_1LC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LD_1RA1RC_1LF1RE_1RB0RE_1RC0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_98 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LA1LC_1RG1LE_---0LF_1LB0LF_1LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LD_1RA1RC_1LG1RE_---0RF_1RB0RF_1RC0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_029_99 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA1LD_1LE1LB_0RF1LG_---1RA_1LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA1RD_1RE1RB_0LF1RG_---1LA_1RB0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
