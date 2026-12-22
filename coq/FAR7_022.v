(* FAR7_022.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 22/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (12%uint63, 35%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (12%uint63, 37%uint63); (49%uint63, 4%uint63); (50%uint63, 4%uint63); (51%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (52%uint63, 4%uint63); (13%uint63, 36%uint63); (53%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 40%uint63); (13%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 47%uint63); (11%uint63, 48%uint63); (11%uint63, 55%uint63); (11%uint63, 55%uint63); (12%uint63, 44%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (48%uint63, 4%uint63); (49%uint63, 4%uint63); (50%uint63, 4%uint63); (52%uint63, 4%uint63); (54%uint63, 4%uint63); (55%uint63, 4%uint63); (55%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (13%uint63, 36%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 47%uint63); (12%uint63, 44%uint63); (11%uint63, 51%uint63); (12%uint63, 44%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (62%uint63, 9%uint63); (62%uint63, 9%uint63); (11%uint63, 29%uint63); (11%uint63, 27%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 21%uint63); (30%uint63, 3%uint63); (10%uint63, 22%uint63); (12%uint63, 23%uint63); (14%uint63, 24%uint63); (31%uint63, 4%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (32%uint63, 5%uint63); (19%uint63, 28%uint63); (33%uint63, 7%uint63); (20%uint63, 29%uint63); (34%uint63, 8%uint63); (20%uint63, 29%uint63); (35%uint63, 9%uint63); (36%uint63, 11%uint63); (37%uint63, 13%uint63); (38%uint63, 15%uint63); (38%uint63, 15%uint63); (39%uint63, 50%uint63); (41%uint63, 50%uint63); (42%uint63, 50%uint63); (43%uint63, 50%uint63); (44%uint63, 50%uint63); (45%uint63, 50%uint63); (46%uint63, 50%uint63); (47%uint63, 50%uint63); (47%uint63, 50%uint63); (30%uint63, 54%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (31%uint63, 49%uint63); (37%uint63, 13%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63); (37%uint63, 13%uint63); (60%uint63, 23%uint63); (62%uint63, 52%uint63); (17%uint63, 26%uint63); (63%uint63, 58%uint63); (17%uint63, 26%uint63); (10%uint63, 22%uint63); (10%uint63, 22%uint63); (17%uint63, 26%uint63); (10%uint63, 22%uint63); (63%uint63, 58%uint63); (10%uint63, 22%uint63); (33%uint63, 7%uint63); (35%uint63, 9%uint63); (31%uint63, 49%uint63); (31%uint63, 49%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (11%uint63, 4%uint63); (3%uint63, 8%uint63); (13%uint63, 6%uint63); (5%uint63, 23%uint63); (28%uint63, 10%uint63); (7%uint63, 36%uint63); (49%uint63, 19%uint63); (9%uint63, 18%uint63); (29%uint63, 20%uint63); (15%uint63, 46%uint63); (11%uint63, 12%uint63); (16%uint63, 23%uint63); (11%uint63, 14%uint63); (17%uint63, 23%uint63); (59%uint63, 22%uint63); (28%uint63, 31%uint63); (28%uint63, 32%uint63); (21%uint63, 40%uint63); (25%uint63, 46%uint63); (41%uint63, 36%uint63); (53%uint63, 51%uint63); (27%uint63, 46%uint63); (24%uint63, 56%uint63); (29%uint63, 52%uint63); (59%uint63, 22%uint63); (44%uint63, 23%uint63); (59%uint63, 22%uint63); (11%uint63, 30%uint63); (11%uint63, 26%uint63); (37%uint63, 23%uint63); (33%uint63, 46%uint63); (34%uint63, 46%uint63); (59%uint63, 38%uint63); (59%uint63, 39%uint63); (29%uint63, 62%uint63); (35%uint63, 56%uint63); (28%uint63, 57%uint63); (42%uint63, 46%uint63); (43%uint63, 46%uint63); (48%uint63, 40%uint63); (49%uint63, 19%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (28%uint63, 32%uint63); (29%uint63, 62%uint63); (45%uint63, 56%uint63); (44%uint63, 23%uint63); (53%uint63, 51%uint63); (11%uint63, 50%uint63); (60%uint63, 23%uint63); (41%uint63, 36%uint63); (41%uint63, 36%uint63); (11%uint63, 47%uint63); (59%uint63, 61%uint63); (53%uint63, 51%uint63); (55%uint63, 40%uint63); (54%uint63, 46%uint63); (60%uint63, 23%uint63); (11%uint63, 58%uint63); (28%uint63, 57%uint63); (43%uint63, 46%uint63); (41%uint63, 36%uint63); (29%uint63, 62%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (11%uint63, 4%uint63); (3%uint63, 7%uint63); (12%uint63, 6%uint63); (5%uint63, 22%uint63); (24%uint63, 9%uint63); (8%uint63, 35%uint63); (10%uint63, 20%uint63); (44%uint63, 19%uint63); (15%uint63, 41%uint63); (29%uint63, 18%uint63); (11%uint63, 13%uint63); (11%uint63, 14%uint63); (16%uint63, 22%uint63); (17%uint63, 22%uint63); (54%uint63, 23%uint63); (24%uint63, 26%uint63); (24%uint63, 27%uint63); (45%uint63, 35%uint63); (30%uint63, 63%uint63); (21%uint63, 38%uint63); (55%uint63, 43%uint63); (25%uint63, 59%uint63); (33%uint63, 63%uint63); (11%uint63, 31%uint63); (29%uint63, 51%uint63); (32%uint63, 41%uint63); (34%uint63, 41%uint63); (39%uint63, 22%uint63); (11%uint63, 28%uint63); (54%uint63, 23%uint63); (36%uint63, 22%uint63); (54%uint63, 40%uint63); (54%uint63, 23%uint63); (54%uint63, 42%uint63); (37%uint63, 59%uint63); (24%uint63, 46%uint63); (29%uint63, 62%uint63); (48%uint63, 38%uint63); (24%uint63, 27%uint63); (49%uint63, 63%uint63); (47%uint63, 59%uint63); (50%uint63, 63%uint63); (45%uint63, 35%uint63); (11%uint63, 56%uint63); (44%uint63, 19%uint63); (52%uint63, 41%uint63); (29%uint63, 62%uint63); (55%uint63, 43%uint63); (54%uint63, 23%uint63); (54%uint63, 23%uint63); (45%uint63, 35%uint63); (54%uint63, 42%uint63); (55%uint63, 43%uint63); (11%uint63, 56%uint63); (11%uint63, 58%uint63); (57%uint63, 22%uint63); (24%uint63, 46%uint63); (61%uint63, 22%uint63); (53%uint63, 38%uint63); (24%uint63, 46%uint63); (24%uint63, 27%uint63); (45%uint63, 35%uint63); (47%uint63, 59%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 11%uint63); (9%uint63, 6%uint63); (5%uint63, 21%uint63); (19%uint63, 8%uint63); (10%uint63, 37%uint63); (7%uint63, 13%uint63); (14%uint63, 44%uint63); (7%uint63, 15%uint63); (41%uint63, 18%uint63); (12%uint63, 26%uint63); (25%uint63, 23%uint63); (16%uint63, 21%uint63); (50%uint63, 20%uint63); (17%uint63, 21%uint63); (43%uint63, 22%uint63); (45%uint63, 24%uint63); (35%uint63, 62%uint63); (7%uint63, 31%uint63); (39%uint63, 63%uint63); (27%uint63, 26%uint63); (29%uint63, 44%uint63); (53%uint63, 37%uint63); (30%uint63, 44%uint63); (7%uint63, 36%uint63); (28%uint63, 59%uint63); (25%uint63, 55%uint63); (47%uint63, 60%uint63); (50%uint63, 32%uint63); (50%uint63, 33%uint63); (34%uint63, 21%uint63); (51%uint63, 63%uint63); (52%uint63, 63%uint63); (45%uint63, 42%uint63); (50%uint63, 20%uint63); (38%uint63, 21%uint63); (40%uint63, 26%uint63); (45%uint63, 24%uint63); (50%uint63, 20%uint63); (25%uint63, 55%uint63); (7%uint63, 56%uint63); (46%uint63, 44%uint63); (7%uint63, 31%uint63); (49%uint63, 26%uint63); (7%uint63, 31%uint63); (50%uint63, 48%uint63); (7%uint63, 58%uint63); (52%uint63, 63%uint63); (25%uint63, 55%uint63); (7%uint63, 61%uint63); (50%uint63, 20%uint63); (50%uint63, 20%uint63); (41%uint63, 18%uint63); (45%uint63, 24%uint63); (53%uint63, 37%uint63); (57%uint63, 21%uint63); (45%uint63, 42%uint63); (54%uint63, 21%uint63); (28%uint63, 59%uint63); (53%uint63, 37%uint63); (57%uint63, 21%uint63); (49%uint63, 26%uint63); (49%uint63, 26%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 9%uint63); (8%uint63, 6%uint63); (5%uint63, 20%uint63); (18%uint63, 11%uint63); (10%uint63, 30%uint63); (7%uint63, 12%uint63); (7%uint63, 14%uint63); (13%uint63, 22%uint63); (40%uint63, 19%uint63); (17%uint63, 41%uint63); (15%uint63, 20%uint63); (24%uint63, 23%uint63); (16%uint63, 20%uint63); (45%uint63, 26%uint63); (50%uint63, 27%uint63); (42%uint63, 21%uint63); (7%uint63, 28%uint63); (35%uint63, 58%uint63); (31%uint63, 22%uint63); (39%uint63, 59%uint63); (25%uint63, 49%uint63); (46%uint63, 30%uint63); (7%uint63, 32%uint63); (43%uint63, 23%uint63); (33%uint63, 41%uint63); (34%uint63, 41%uint63); (29%uint63, 20%uint63); (50%uint63, 48%uint63); (44%uint63, 22%uint63); (24%uint63, 54%uint63); (38%uint63, 20%uint63); (42%uint63, 36%uint63); (42%uint63, 37%uint63); (42%uint63, 21%uint63); (51%uint63, 59%uint63); (52%uint63, 59%uint63); (50%uint63, 27%uint63); (42%uint63, 21%uint63); (7%uint63, 47%uint63); (60%uint63, 22%uint63); (7%uint63, 62%uint63); (7%uint63, 61%uint63); (24%uint63, 54%uint63); (7%uint63, 28%uint63); (40%uint63, 19%uint63); (57%uint63, 20%uint63); (53%uint63, 41%uint63); (25%uint63, 49%uint63); (7%uint63, 28%uint63); (42%uint63, 21%uint63); (42%uint63, 21%uint63); (42%uint63, 56%uint63); (46%uint63, 30%uint63); (50%uint63, 27%uint63); (52%uint63, 59%uint63); (50%uint63, 48%uint63); (60%uint63, 22%uint63); (60%uint63, 22%uint63); (24%uint63, 54%uint63); (55%uint63, 20%uint63); (57%uint63, 20%uint63); (43%uint63, 23%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 25%uint63); (23%uint63, 10%uint63); (24%uint63, 11%uint63); (4%uint63, 35%uint63); (5%uint63, 36%uint63); (27%uint63, 16%uint63); (28%uint63, 17%uint63); (8%uint63, 37%uint63); (9%uint63, 38%uint63); (30%uint63, 18%uint63); (31%uint63, 19%uint63); (33%uint63, 20%uint63); (33%uint63, 20%uint63); (12%uint63, 38%uint63); (13%uint63, 38%uint63); (14%uint63, 38%uint63); (15%uint63, 38%uint63); (15%uint63, 38%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (26%uint63, 25%uint63); (22%uint63, 34%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (24%uint63, 32%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (9%uint63, 56%uint63); (21%uint63, 6%uint63); (29%uint63, 36%uint63); (48%uint63, 25%uint63); (49%uint63, 25%uint63); (50%uint63, 25%uint63); (51%uint63, 25%uint63); (9%uint63, 58%uint63); (9%uint63, 59%uint63); (9%uint63, 60%uint63); (9%uint63, 60%uint63); (24%uint63, 39%uint63); (24%uint63, 40%uint63); (24%uint63, 41%uint63); (24%uint63, 42%uint63); (24%uint63, 42%uint63); (22%uint63, 52%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (43%uint63, 36%uint63); (44%uint63, 36%uint63); (45%uint63, 36%uint63); (46%uint63, 36%uint63); (57%uint63, 25%uint63); (22%uint63, 63%uint63); (61%uint63, 25%uint63); (62%uint63, 25%uint63); (62%uint63, 25%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (47%uint63, 36%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 7%uint63); (10%uint63, 3%uint63); (6%uint63, 15%uint63); (14%uint63, 5%uint63); (9%uint63, 19%uint63); (31%uint63, 8%uint63); (11%uint63, 22%uint63); (16%uint63, 32%uint63); (62%uint63, 20%uint63); (10%uint63, 12%uint63); (29%uint63, 17%uint63); (18%uint63, 15%uint63); (21%uint63, 15%uint63); (10%uint63, 13%uint63); (27%uint63, 50%uint63); (62%uint63, 23%uint63); (45%uint63, 54%uint63); (31%uint63, 24%uint63); (43%uint63, 50%uint63); (36%uint63, 47%uint63); (31%uint63, 26%uint63); (25%uint63, 39%uint63); (37%uint63, 48%uint63); (33%uint63, 32%uint63); (56%uint63, 34%uint63); (35%uint63, 32%uint63); (29%uint63, 42%uint63); (46%uint63, 15%uint63); (10%uint63, 28%uint63); (38%uint63, 15%uint63); (10%uint63, 30%uint63); (55%uint63, 50%uint63); (62%uint63, 40%uint63); (45%uint63, 54%uint63); (62%uint63, 41%uint63); (62%uint63, 59%uint63); (62%uint63, 60%uint63); (31%uint63, 44%uint63); (61%uint63, 39%uint63); (57%uint63, 48%uint63); (58%uint63, 48%uint63); (45%uint63, 54%uint63); (29%uint63, 52%uint63); (51%uint63, 32%uint63); (62%uint63, 20%uint63); (31%uint63, 26%uint63); (55%uint63, 50%uint63); (55%uint63, 50%uint63); (38%uint63, 15%uint63); (25%uint63, 39%uint63); (62%uint63, 41%uint63); (45%uint63, 54%uint63); (46%uint63, 15%uint63); (43%uint63, 50%uint63); (29%uint63, 52%uint63); (10%uint63, 53%uint63); (62%uint63, 60%uint63); (62%uint63, 60%uint63); (37%uint63, 48%uint63); (37%uint63, 48%uint63); (56%uint63, 34%uint63); (10%uint63, 49%uint63); (38%uint63, 15%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 7%uint63); (11%uint63, 3%uint63); (6%uint63, 15%uint63); (14%uint63, 5%uint63); (9%uint63, 18%uint63); (31%uint63, 8%uint63); (10%uint63, 22%uint63); (16%uint63, 28%uint63); (51%uint63, 21%uint63); (32%uint63, 17%uint63); (11%uint63, 12%uint63); (19%uint63, 15%uint63); (20%uint63, 15%uint63); (11%uint63, 13%uint63); (27%uint63, 22%uint63); (60%uint63, 23%uint63); (44%uint63, 63%uint63); (41%uint63, 22%uint63); (31%uint63, 25%uint63); (31%uint63, 26%uint63); (33%uint63, 45%uint63); (24%uint63, 40%uint63); (37%uint63, 49%uint63); (59%uint63, 34%uint63); (35%uint63, 28%uint63); (36%uint63, 28%uint63); (32%uint63, 38%uint63); (53%uint63, 22%uint63); (47%uint63, 15%uint63); (39%uint63, 15%uint63); (11%uint63, 30%uint63); (11%uint63, 29%uint63); (60%uint63, 54%uint63); (44%uint63, 63%uint63); (60%uint63, 42%uint63); (60%uint63, 43%uint63); (60%uint63, 55%uint63); (44%uint63, 63%uint63); (31%uint63, 48%uint63); (62%uint63, 40%uint63); (32%uint63, 52%uint63); (56%uint63, 49%uint63); (57%uint63, 49%uint63); (51%uint63, 21%uint63); (53%uint63, 22%uint63); (39%uint63, 15%uint63); (31%uint63, 26%uint63); (36%uint63, 28%uint63); (53%uint63, 22%uint63); (47%uint63, 15%uint63); (11%uint63, 46%uint63); (44%uint63, 63%uint63); (32%uint63, 52%uint63); (37%uint63, 49%uint63); (37%uint63, 49%uint63); (60%uint63, 55%uint63); (60%uint63, 55%uint63); (39%uint63, 15%uint63); (11%uint63, 50%uint63); (11%uint63, 58%uint63); (59%uint63, 34%uint63); (59%uint63, 34%uint63); (41%uint63, 22%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 57%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 40%uint63); (58%uint63, 21%uint63); (2%uint63, 52%uint63); (59%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (2%uint63, 53%uint63); (59%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (39%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 3%uint63); (12%uint63, 30%uint63); (15%uint63, 4%uint63); (17%uint63, 5%uint63); (19%uint63, 6%uint63); (21%uint63, 7%uint63); (22%uint63, 8%uint63); (25%uint63, 9%uint63); (26%uint63, 10%uint63); (29%uint63, 11%uint63); (29%uint63, 11%uint63); (32%uint63, 31%uint63); (14%uint63, 34%uint63); (35%uint63, 33%uint63); (16%uint63, 38%uint63); (42%uint63, 36%uint63); (18%uint63, 40%uint63); (46%uint63, 37%uint63); (20%uint63, 43%uint63); (48%uint63, 39%uint63); (23%uint63, 47%uint63); (24%uint63, 49%uint63); (50%uint63, 41%uint63); (52%uint63, 44%uint63); (27%uint63, 51%uint63); (28%uint63, 53%uint63); (54%uint63, 45%uint63); (54%uint63, 45%uint63); (28%uint63, 53%uint63); (55%uint63, 56%uint63); (57%uint63, 61%uint63); (32%uint63, 31%uint63); (58%uint63, 61%uint63); (55%uint63, 56%uint63); (32%uint63, 31%uint63); (63%uint63, 61%uint63); (63%uint63, 61%uint63); (55%uint63, 56%uint63); (63%uint63, 61%uint63); (55%uint63, 56%uint63); (63%uint63, 61%uint63); (32%uint63, 31%uint63); (55%uint63, 56%uint63); (63%uint63, 61%uint63); (63%uint63, 61%uint63); (32%uint63, 31%uint63); (55%uint63, 56%uint63); (32%uint63, 31%uint63); (55%uint63, 56%uint63); (32%uint63, 31%uint63); (55%uint63, 56%uint63); (32%uint63, 31%uint63); (55%uint63, 56%uint63); (32%uint63, 31%uint63); (59%uint63, 34%uint63); (15%uint63, 4%uint63); (60%uint63, 34%uint63); (60%uint63, 34%uint63); (35%uint63, 33%uint63); (35%uint63, 33%uint63); (15%uint63, 4%uint63); (21%uint63, 7%uint63); (60%uint63, 34%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 3%uint63); (22%uint63, 21%uint63); (13%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 6%uint63); (16%uint63, 7%uint63); (17%uint63, 8%uint63); (18%uint63, 9%uint63); (19%uint63, 10%uint63); (20%uint63, 11%uint63); (20%uint63, 11%uint63); (23%uint63, 33%uint63); (24%uint63, 38%uint63); (25%uint63, 41%uint63); (26%uint63, 42%uint63); (27%uint63, 43%uint63); (28%uint63, 44%uint63); (29%uint63, 45%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (48%uint63, 47%uint63); (53%uint63, 31%uint63); (53%uint63, 32%uint63); (53%uint63, 34%uint63); (53%uint63, 35%uint63); (53%uint63, 36%uint63); (53%uint63, 37%uint63); (53%uint63, 39%uint63); (53%uint63, 40%uint63); (53%uint63, 40%uint63); (49%uint63, 57%uint63); (55%uint63, 57%uint63); (48%uint63, 47%uint63); (58%uint63, 57%uint63); (58%uint63, 57%uint63); (58%uint63, 57%uint63); (58%uint63, 57%uint63); (48%uint63, 47%uint63); (58%uint63, 57%uint63); (58%uint63, 57%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (13%uint63, 60%uint63); (50%uint63, 52%uint63); (51%uint63, 54%uint63); (53%uint63, 32%uint63); (53%uint63, 32%uint63); (48%uint63, 47%uint63); (53%uint63, 31%uint63); (48%uint63, 47%uint63); (56%uint63, 62%uint63); (53%uint63, 32%uint63); (13%uint63, 60%uint63); (63%uint63, 62%uint63); (15%uint63, 61%uint63); (14%uint63, 59%uint63); (16%uint63, 7%uint63); (48%uint63, 47%uint63); (53%uint63, 32%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (16%uint63, 4%uint63); (30%uint63, 12%uint63); (18%uint63, 5%uint63); (19%uint63, 6%uint63); (20%uint63, 7%uint63); (22%uint63, 8%uint63); (24%uint63, 9%uint63); (26%uint63, 10%uint63); (28%uint63, 11%uint63); (28%uint63, 11%uint63); (41%uint63, 39%uint63); (31%uint63, 49%uint63); (42%uint63, 40%uint63); (43%uint63, 44%uint63); (32%uint63, 56%uint63); (46%uint63, 45%uint63); (33%uint63, 57%uint63); (34%uint63, 58%uint63); (35%uint63, 59%uint63); (52%uint63, 47%uint63); (36%uint63, 60%uint63); (53%uint63, 48%uint63); (37%uint63, 61%uint63); (54%uint63, 50%uint63); (38%uint63, 62%uint63); (55%uint63, 51%uint63); (38%uint63, 62%uint63); (55%uint63, 51%uint63); (30%uint63, 14%uint63); (30%uint63, 15%uint63); (30%uint63, 17%uint63); (30%uint63, 21%uint63); (30%uint63, 23%uint63); (30%uint63, 25%uint63); (30%uint63, 27%uint63); (30%uint63, 29%uint63); (30%uint63, 29%uint63); (16%uint63, 4%uint63); (16%uint63, 4%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (16%uint63, 4%uint63); (16%uint63, 4%uint63); (63%uint63, 49%uint63); (16%uint63, 4%uint63); (16%uint63, 4%uint63); (41%uint63, 39%uint63); (16%uint63, 4%uint63); (16%uint63, 4%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (41%uint63, 39%uint63); (30%uint63, 15%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_022_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_0LA1LF_0LD0RA_0LA1LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_0RA1RF_0RD0LA_0RA1RE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_1LA0LE_1LC0LF_1RA1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_1RA0RE_1RC0RF_1LA1RE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_1LA1LC_1LC0LF_1RA1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_1RA1RC_1RC0RF_1LA1RE_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_1LD0LE_1LC0LF_1RA1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_1RD0RE_1RC0RF_1LA1RE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RE0RD_1LA0RF_1LA1LD_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LE0LD_1RA0LF_1RA1RD_1LG1LC_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_05 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LD0RC_1LA0RF_0LD1RD_0RG0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RB1LC_1RD0LC_1RA0LF_0RD1LD_0LG0LA_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_06 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LD_1RE0LA_0LC0RF_1RG1RA_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC---_0RD1RD_1LE0RA_0RC0LF_1LG1LA_1LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_07 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1RE0RG_1LF0RA_0LG1LF_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1LE0LG_1RF0LA_0RG1RF_0RA1LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_08 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RC0LD_1LB0RE_1RF---_0RA0RG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LC0RD_1RB0LE_1LF---_0LA0LG_0LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_09 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RD0RE_0RG1RF_1LC1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LD0LE_0LG1LF_1RC1LA_---0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_10 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RD0RE_1RG1RF_1LC1RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LD0LE_1LG1LF_1RC1LA_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_11 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RE0RA_1RF0RG_0LE---_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LE0LA_1LF0LG_0RE---_1RC1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_12 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RE1RD_1RF0RG_0RA---_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LE1LD_1LF0LG_0LA---_0RG1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_13 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RG0RA_1RF0RB_0LE1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LG0LA_1LF0LB_0RE1LG_---0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_14 : ~halts (TM_from_str "1RB0LE_1LC0LD_1LD1LB_0RA1LC_1LF1RD_1RG0RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RD_1RD1RB_0LA1RC_1RF1LD_1LG0LE_---1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_15 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LD0LC_1RE0LA_0RF0RG_1RA0RC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RF_0RD0RC_1LE0RA_0LF0LG_1LA0LC_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_16 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD1LB_0RE0LA_1RF1RC_0RA---_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LD1RB_0LE0RA_1LF1LC_0LA---_0RB0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0LD_1RF0LB_1RA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0RD_1LF0RB_1LA1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LB_1RF1LA_0LC1RG_0RE---_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1RB_1LF1RA_0RC1LG_0LE---_1RA0LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LB_1RG0LE_0LC1RF_1LA0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1RB_1LG0RE_0RC1LF_1RA0LF_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LB_1RG1RA_0LC1RF_1LA0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1RB_1LG1LA_0RC1LF_1RA0LF_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF0LD_1LE1LB_0LB1LB_---1RG_0RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF0RD_1RE1RB_0RB1RB_---1LG_0LD1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_22 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_0RA0LA_0LC0RF_0RG---_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RD1RA_0LA0RA_0RC0LF_0LG---_1LA0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_23 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1RB_0RF0RA_0LC---_1RC1RG_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LB_1RD1LB_0LF0LA_0RC---_1LC1LG_1LE0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_24 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD0LC_1LA0RF_0RD1LF_1RG0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD0RC_1RA0LF_0LD1RF_1LG0RB_---0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_25 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG1LA_1RC0RE_1LF1RB_0LA0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LG1RA_1LC0LE_1RF1LB_0RA0RB_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_26 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LE1RF_0LB0RG_1RA---_1LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RE1LF_0RB0LG_1LA---_1RD0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_27 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_28 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_0RC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_29 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_0RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_30 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_31 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_32 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_33 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_1RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_34 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE0LG_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_35 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_0RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_36 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_0RC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_37 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_38 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_39 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_40 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_41 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_1RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_42 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_43 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LE1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RE1LG_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_44 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LB0LE_1LG0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RB0RE_1RG0LG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_45 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD1LD_0RG0RC_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD1RD_0LG0LC_0RC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_46 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD1LD_1LA0RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD1RD_1RA0LG_1RA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_47 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD1LD_1LA1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD1RD_1RA1LG_0RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_48 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD1LD_1LA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD1RD_1RA1LG_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_49 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD1LD_1RG0RC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD1RD_1LG0LC_1RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_50 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0LB1RF_0LA---_1LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0RB1LF_0RA---_1RE0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_51 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0LB1RF_0LA---_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0RB1LF_0RA---_1RE1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_52 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA1RF_0LB0LE_0LF0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA1LF_0RB0RE_0RF0LG_1RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_53 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RG1RA_0LB1LF_1LA0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LG1LA_0RB1RF_1RA0LF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_54 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_1RA0LC_1RF0RG_1RD0RA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_1LA0RC_1LF0LG_1LD0LA_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_55 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_1RA0LC_1RF1RG_1RD0RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_1LA0RC_1LF1LG_1LD0LA_0RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_56 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RC0LD_1LA0LB_0RF0LA_0LG1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LC0RD_1RA0RB_0LF0RA_0RG1LG_1LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_57 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RG0LD_1RA1RE_1LF0RF_0RC0LA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LG0RD_1LA1LE_1RF0LF_0LC0RA_---1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_58 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD1LB_0RG0RA_1LF1RD_1LB0LB_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD1RB_0LG0LA_1RF1LD_1RB0RB_---1RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_59 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD1LB_1RG0RA_1LF1RD_1LB0LB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD1RB_1LG0LA_1RF1LD_1RB0RB_---0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_60 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1RD_1LB0LB_1LD1RF_0RG0RA_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF1LD_1RB0RB_1RD1LF_0LG0LA_---1RA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_61 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1RD_1LB0LB_1LD1RF_1RG0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF1LD_1RB0RB_1RD1LF_1LG0LA_---0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_62 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LB_0LE0RG_1RF0LA_0RA0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD0RB_0RE0LG_1LF0RA_0LA0LD_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_63 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LC_1RE0LA_0RF0RG_1RA0RC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD0RC_1LE0RA_0LF0LG_1LA0LC_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_64 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA1LD_1LB0RC_1LA0LA_0RD1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0LA1RD_1RB0LC_1RA0RA_0LD1LG_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_65 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RB1LD_0RE1LA_0LA1LB_---1RG_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0LB1RD_0LE1RA_0RA1RB_---1LG_0LA1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_66 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RD1LD_1RE0RD_1LA0LA_0RE0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0LD1RD_1LE0LD_1RA0RA_0LE0LG_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_67 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE1LD_1RE0RD_1LA0LA_0RE1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_0LE1RD_1LE0LD_1RA0RA_0LE1LG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_68 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_1RG0RE_0RB0LA_---1RC_1RE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1LD_1LG0LE_0LB0RA_---1LC_1LE0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_69 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RG_1RF0RD_0RD---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LG_1LF0LD_0LD---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_70 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RG_1RF0RE_0RD---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LG_1LF0LE_0LD---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_71 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RG_1RF1RA_0RD---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LG_1LF1LA_0LD---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_72 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0RA0LB_1LA1RD_0LD1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0LA0RB_1RA1LD_0RD1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_73 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0RA0LB_1LA1RD_1RB1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_0LA0RB_1RA1LD_1LB1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_74 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LD_0LE0LB_1RF1LD_0RA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RD_0RE0RB_1LF1RD_0LA1LG_0LD---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_75 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LD_1RE0RD_1LA0LA_0RE1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RD_1LE0LD_1RA0RA_0LE1LG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_76 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE0RD_0LE1LB_1LA1LD_1RG1RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE0LD_0RE1RB_1RA1RD_1LG1LD_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_77 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE0RD_1RE0RC_1LA1LB_1RG1RD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE0LD_1LE0LC_1RA1RB_1LG1LD_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_78 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LE0LB_1RF1LA_0RC0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LA0RD_1RE0RB_1LF1RA_0LC0LG_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_79 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LE0LB_1RF1LA_0RC0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LA0RD_1RE0RB_1LF1RA_0LC0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_80 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LB_0RG0RA_1LE0LB_0LA1RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RB_0LG0LA_1RE0RB_0RA1LD_---1RA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_81 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LB_1RG0RA_1LE0LB_0LA1RD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RB_1LG0LA_1RE0RB_0RA1LD_---0LF") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_82 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LB_1RG0RA_1RC1RF_1RA0LG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RB_1LG0LA_1LC1LF_1LA0RG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_83 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF0LD_1LE0RG_0LC0LA_1RG---_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LF0RD_1RE0LG_0RC0RA_1LG---_0LA1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_84 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1LD_1RC1RA_1RA1LF_1LA1LB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1RD_1LC1LA_1LA1RF_1RA1RB_---0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_85 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1RD_1LE1RD_0RD1LF_1RA1LA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1LD_1RE1LD_0LD1RF_1LA1RA_---0LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_86 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD1LB_0RE0RA_1LF1LA_---0LB_0LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD1RB_0LE0LA_1RF1RA_---0RB_0RA1LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_87 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_0LE0LF_1RC1LD_0RA0RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF1RD_0RE0RF_1LC1RD_0LA0LC_0RD---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_88 : ~halts (TM_from_str "1RB0LE_1LC1LA_1LE0RD_0RG1RE_1LF1RB_1RC0LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RA_1RE0LD_0LG1LE_1RF1LB_1LC0RB_---1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_89 : ~halts (TM_from_str "1RB0LE_1LC1LA_1LE0RD_1RG1RE_1LF1RB_1RC0LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RA_1RE0LD_1LG1LE_1RF1LB_1LC0RB_---1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_90 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RF0RD_1RC0LE_0LC0LB_1LE1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RA_1LF0LD_1LC0RE_0RC0RB_1RE1LG_1LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_022_91 : ~halts (TM_from_str "1RB0LE_1LC1LC_1RB0LD_1RE1LA_0RF0RD_1RC1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RC_1LB0RD_1LE1RA_0LF0LD_1LC1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_92 : ~halts (TM_from_str "1RB0LE_1LC1LE_1RD0RC_0LB1RF_1LF1LD_0RG1LA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RE_1LD0LC_0RB1LF_1RF1RD_0LG1RA_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_93 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD0LB_1RE1RA_1RG0RF_1LB0RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD0RB_1LE1LA_1LG0LF_1RB0LE_---0LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_94 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD1RC_1RF0RA_1LB0LB_1LE0RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD1LC_1LF0LA_1RB0RB_1RE0LG_---1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_022_95 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0LB_1RE0RF_---1LF_1RA1RD_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD0RB_1LE0LF_---1RF_1LA1LD_1RB0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_022_96 : ~halts (TM_from_str "1RB0LE_1LC1RA_---0LD_1RA1LD_1RF1LE_0RG1LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_---0RD_1LA1RD_1LF1RE_0LG1RA_---0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_97 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1LA0LA_0RF0RE_1RC0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_1RA0RA_0LF0LE_1LC0LG_1RF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_98 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1LA0LA_0RF0RE_1RC1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_1RA0RA_0LF0LE_1LC1LG_0RD---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_022_99 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1LA0LA_0RF0RE_1RC1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LB0RD_1RA0RA_0LF0LE_1LC1LG_0LD---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
