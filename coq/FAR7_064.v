(* FAR7_064.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 64/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 6%uint63); (60%uint63, 3%uint63); (19%uint63, 7%uint63); (38%uint63, 10%uint63); (61%uint63, 4%uint63); (9%uint63, 54%uint63); (13%uint63, 54%uint63); (39%uint63, 31%uint63); (61%uint63, 8%uint63); (14%uint63, 54%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (61%uint63, 11%uint63); (61%uint63, 12%uint63); (49%uint63, 42%uint63); (61%uint63, 15%uint63); (16%uint63, 54%uint63); (38%uint63, 17%uint63); (63%uint63, 18%uint63); (27%uint63, 54%uint63); (28%uint63, 54%uint63); (29%uint63, 54%uint63); (30%uint63, 54%uint63); (58%uint63, 55%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (61%uint63, 24%uint63); (61%uint63, 25%uint63); (61%uint63, 26%uint63); (61%uint63, 26%uint63); (44%uint63, 54%uint63); (46%uint63, 54%uint63); (47%uint63, 54%uint63); (38%uint63, 20%uint63); (38%uint63, 21%uint63); (38%uint63, 22%uint63); (38%uint63, 23%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (48%uint63, 54%uint63); (30%uint63, 54%uint63); (61%uint63, 50%uint63); (38%uint63, 43%uint63); (61%uint63, 51%uint63); (61%uint63, 52%uint63); (61%uint63, 53%uint63); (63%uint63, 45%uint63); (41%uint63, 33%uint63); (41%uint63, 33%uint63); (41%uint63, 33%uint63); (41%uint63, 33%uint63); (9%uint63, 54%uint63); (62%uint63, 54%uint63); (62%uint63, 54%uint63); (38%uint63, 43%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (61%uint63, 53%uint63); (60%uint63, 3%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (2%uint63, 3%uint63); (18%uint63, 8%uint63); (2%uint63, 5%uint63); (35%uint63, 10%uint63); (7%uint63, 56%uint63); (2%uint63, 9%uint63); (13%uint63, 56%uint63); (38%uint63, 20%uint63); (14%uint63, 56%uint63); (40%uint63, 21%uint63); (42%uint63, 22%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (50%uint63, 34%uint63); (2%uint63, 15%uint63); (16%uint63, 56%uint63); (2%uint63, 19%uint63); (35%uint63, 17%uint63); (43%uint63, 56%uint63); (44%uint63, 56%uint63); (45%uint63, 56%uint63); (50%uint63, 47%uint63); (50%uint63, 48%uint63); (50%uint63, 48%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (2%uint63, 25%uint63); (26%uint63, 56%uint63); (27%uint63, 56%uint63); (2%uint63, 25%uint63); (28%uint63, 56%uint63); (31%uint63, 56%uint63); (46%uint63, 56%uint63); (2%uint63, 36%uint63); (35%uint63, 29%uint63); (35%uint63, 30%uint63); (2%uint63, 37%uint63); (35%uint63, 32%uint63); (2%uint63, 39%uint63); (35%uint63, 33%uint63); (2%uint63, 41%uint63); (2%uint63, 51%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (60%uint63, 56%uint63); (60%uint63, 56%uint63); (31%uint63, 56%uint63); (2%uint63, 52%uint63); (42%uint63, 22%uint63); (35%uint63, 49%uint63); (42%uint63, 22%uint63); (42%uint63, 22%uint63); (42%uint63, 22%uint63); (7%uint63, 56%uint63); (18%uint63, 8%uint63); (18%uint63, 8%uint63); (18%uint63, 8%uint63); (2%uint63, 55%uint63); (18%uint63, 8%uint63); (18%uint63, 8%uint63); (18%uint63, 8%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (21%uint63, 26%uint63); (29%uint63, 26%uint63); (30%uint63, 26%uint63); (36%uint63, 26%uint63); (38%uint63, 26%uint63); (40%uint63, 26%uint63); (42%uint63, 26%uint63); (49%uint63, 26%uint63); (50%uint63, 26%uint63); (50%uint63, 26%uint63); (23%uint63, 31%uint63); (62%uint63, 35%uint63); (43%uint63, 55%uint63); (62%uint63, 51%uint63); (15%uint63, 33%uint63); (12%uint63, 22%uint63); (19%uint63, 46%uint63); (63%uint63, 41%uint63); (44%uint63, 31%uint63); (45%uint63, 31%uint63); (12%uint63, 24%uint63); (62%uint63, 51%uint63); (16%uint63, 28%uint63); (15%uint63, 47%uint63); (14%uint63, 25%uint63); (52%uint63, 31%uint63); (19%uint63, 46%uint63); (53%uint63, 31%uint63); (63%uint63, 54%uint63); (57%uint63, 31%uint63); (18%uint63, 27%uint63); (60%uint63, 31%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (20%uint63, 10%uint63); (16%uint63, 39%uint63); (15%uint63, 61%uint63); (60%uint63, 31%uint63); (60%uint63, 31%uint63); (14%uint63, 34%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (18%uint63, 37%uint63); (12%uint63, 32%uint63); (63%uint63, 54%uint63); (43%uint63, 55%uint63); (62%uint63, 51%uint63); (62%uint63, 51%uint63); (43%uint63, 55%uint63); (16%uint63, 56%uint63); (30%uint63, 26%uint63); (42%uint63, 26%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 20%uint63); (46%uint63, 8%uint63); (47%uint63, 13%uint63); (48%uint63, 18%uint63); (50%uint63, 19%uint63); (5%uint63, 14%uint63); (26%uint63, 32%uint63); (27%uint63, 35%uint63); (33%uint63, 41%uint63); (34%uint63, 42%uint63); (5%uint63, 17%uint63); (6%uint63, 9%uint63); (39%uint63, 44%uint63); (40%uint63, 45%uint63); (6%uint63, 10%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (43%uint63, 20%uint63); (40%uint63, 45%uint63); (6%uint63, 11%uint63); (6%uint63, 12%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (50%uint63, 24%uint63); (50%uint63, 25%uint63); (6%uint63, 15%uint63); (6%uint63, 16%uint63); (5%uint63, 36%uint63); (5%uint63, 37%uint63); (49%uint63, 20%uint63); (50%uint63, 30%uint63); (50%uint63, 31%uint63); (52%uint63, 20%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (5%uint63, 37%uint63); (50%uint63, 38%uint63); (50%uint63, 38%uint63); (55%uint63, 20%uint63); (56%uint63, 20%uint63); (51%uint63, 19%uint63); (59%uint63, 20%uint63); (59%uint63, 20%uint63); (46%uint63, 60%uint63); (46%uint63, 61%uint63); (46%uint63, 62%uint63); (53%uint63, 19%uint63); (46%uint63, 63%uint63); (46%uint63, 63%uint63); (54%uint63, 19%uint63); (46%uint63, 63%uint63); (46%uint63, 63%uint63); (57%uint63, 19%uint63); (58%uint63, 19%uint63); (46%uint63, 63%uint63); (46%uint63, 63%uint63); (58%uint63, 19%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (19%uint63, 3%uint63); (20%uint63, 4%uint63); (23%uint63, 5%uint63); (24%uint63, 6%uint63); (27%uint63, 7%uint63); (32%uint63, 8%uint63); (33%uint63, 9%uint63); (34%uint63, 10%uint63); (34%uint63, 10%uint63); (11%uint63, 12%uint63); (13%uint63, 15%uint63); (11%uint63, 22%uint63); (32%uint63, 31%uint63); (19%uint63, 16%uint63); (20%uint63, 17%uint63); (23%uint63, 18%uint63); (24%uint63, 26%uint63); (11%uint63, 37%uint63); (11%uint63, 38%uint63); (32%uint63, 47%uint63); (13%uint63, 25%uint63); (11%uint63, 42%uint63); (11%uint63, 50%uint63); (19%uint63, 29%uint63); (27%uint63, 14%uint63); (11%uint63, 53%uint63); (23%uint63, 30%uint63); (20%uint63, 28%uint63); (24%uint63, 39%uint63); (33%uint63, 35%uint63); (11%uint63, 61%uint63); (11%uint63, 61%uint63); (11%uint63, 61%uint63); (34%uint63, 10%uint63); (32%uint63, 47%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (27%uint63, 21%uint63); (20%uint63, 46%uint63); (20%uint63, 48%uint63); (13%uint63, 49%uint63); (19%uint63, 40%uint63); (19%uint63, 41%uint63); (20%uint63, 52%uint63); (23%uint63, 51%uint63); (33%uint63, 35%uint63); (23%uint63, 54%uint63); (19%uint63, 45%uint63); (13%uint63, 55%uint63); (24%uint63, 58%uint63); (23%uint63, 60%uint63); (13%uint63, 59%uint63); (24%uint63, 62%uint63); (19%uint63, 57%uint63); (23%uint63, 60%uint63); (20%uint63, 56%uint63); (27%uint63, 36%uint63); (19%uint63, 63%uint63); (24%uint63, 62%uint63); (13%uint63, 59%uint63); (27%uint63, 36%uint63); (20%uint63, 56%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (14%uint63, 3%uint63); (27%uint63, 4%uint63); (27%uint63, 9%uint63); (50%uint63, 11%uint63); (51%uint63, 12%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (27%uint63, 13%uint63); (52%uint63, 15%uint63); (39%uint63, 16%uint63); (40%uint63, 17%uint63); (27%uint63, 18%uint63); (7%uint63, 10%uint63); (55%uint63, 19%uint63); (47%uint63, 41%uint63); (48%uint63, 42%uint63); (27%uint63, 23%uint63); (49%uint63, 43%uint63); (52%uint63, 21%uint63); (55%uint63, 22%uint63); (63%uint63, 44%uint63); (27%uint63, 31%uint63); (55%uint63, 28%uint63); (55%uint63, 29%uint63); (55%uint63, 30%uint63); (7%uint63, 20%uint63); (63%uint63, 53%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (27%uint63, 37%uint63); (52%uint63, 24%uint63); (52%uint63, 25%uint63); (52%uint63, 26%uint63); (52%uint63, 61%uint63); (52%uint63, 62%uint63); (27%uint63, 37%uint63); (55%uint63, 30%uint63); (7%uint63, 35%uint63); (7%uint63, 36%uint63); (27%uint63, 57%uint63); (27%uint63, 58%uint63); (27%uint63, 59%uint63); (27%uint63, 60%uint63); (52%uint63, 38%uint63); (52%uint63, 38%uint63); (7%uint63, 32%uint63); (7%uint63, 33%uint63); (7%uint63, 34%uint63); (7%uint63, 6%uint63); (7%uint63, 6%uint63); (7%uint63, 6%uint63); (27%uint63, 60%uint63); (27%uint63, 60%uint63); (7%uint63, 56%uint63); (52%uint63, 62%uint63); (27%uint63, 13%uint63); (27%uint63, 13%uint63); (27%uint63, 13%uint63); (27%uint63, 13%uint63); (55%uint63, 19%uint63); (55%uint63, 19%uint63); (7%uint63, 45%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (9%uint63, 5%uint63); (22%uint63, 6%uint63); (23%uint63, 7%uint63); (12%uint63, 8%uint63); (10%uint63, 14%uint63); (11%uint63, 21%uint63); (25%uint63, 15%uint63); (23%uint63, 13%uint63); (41%uint63, 18%uint63); (42%uint63, 19%uint63); (23%uint63, 17%uint63); (20%uint63, 46%uint63); (9%uint63, 16%uint63); (61%uint63, 24%uint63); (31%uint63, 28%uint63); (27%uint63, 62%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (42%uint63, 26%uint63); (9%uint63, 45%uint63); (22%uint63, 43%uint63); (22%uint63, 44%uint63); (61%uint63, 24%uint63); (23%uint63, 49%uint63); (36%uint63, 21%uint63); (42%uint63, 32%uint63); (25%uint63, 15%uint63); (39%uint63, 28%uint63); (40%uint63, 28%uint63); (23%uint63, 38%uint63); (36%uint63, 21%uint63); (50%uint63, 28%uint63); (51%uint63, 28%uint63); (42%uint63, 19%uint63); (42%uint63, 19%uint63); (25%uint63, 15%uint63); (27%uint63, 62%uint63); (23%uint63, 52%uint63); (23%uint63, 53%uint63); (22%uint63, 56%uint63); (22%uint63, 57%uint63); (10%uint63, 47%uint63); (10%uint63, 48%uint63); (31%uint63, 37%uint63); (9%uint63, 45%uint63); (9%uint63, 29%uint63); (9%uint63, 30%uint63); (63%uint63, 62%uint63); (23%uint63, 58%uint63); (23%uint63, 59%uint63); (27%uint63, 62%uint63); (27%uint63, 62%uint63); (9%uint63, 33%uint63); (9%uint63, 34%uint63); (10%uint63, 54%uint63); (10%uint63, 55%uint63); (27%uint63, 62%uint63); (27%uint63, 62%uint63); (36%uint63, 21%uint63); (23%uint63, 49%uint63); (9%uint63, 45%uint63); (42%uint63, 60%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (7%uint63, 24%uint63); (8%uint63, 25%uint63); (17%uint63, 16%uint63); (2%uint63, 9%uint63); (2%uint63, 10%uint63); (53%uint63, 36%uint63); (54%uint63, 37%uint63); (55%uint63, 38%uint63); (56%uint63, 47%uint63); (57%uint63, 50%uint63); (58%uint63, 51%uint63); (58%uint63, 51%uint63); (20%uint63, 59%uint63); (2%uint63, 18%uint63); (23%uint63, 63%uint63); (30%uint63, 63%uint63); (2%uint63, 19%uint63); (28%uint63, 59%uint63); (29%uint63, 59%uint63); (2%uint63, 11%uint63); (17%uint63, 21%uint63); (17%uint63, 22%uint63); (34%uint63, 63%uint63); (35%uint63, 63%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 12%uint63); (43%uint63, 59%uint63); (44%uint63, 59%uint63); (45%uint63, 59%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (17%uint63, 31%uint63); (17%uint63, 32%uint63); (17%uint63, 33%uint63); (48%uint63, 63%uint63); (52%uint63, 59%uint63); (49%uint63, 63%uint63); (49%uint63, 63%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (52%uint63, 59%uint63); (17%uint63, 40%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (17%uint63, 46%uint63); (17%uint63, 46%uint63); (2%uint63, 42%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (20%uint63, 60%uint63); (20%uint63, 61%uint63); (20%uint63, 62%uint63); (20%uint63, 62%uint63); (17%uint63, 22%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (13%uint63, 8%uint63); (14%uint63, 9%uint63); (26%uint63, 25%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (30%uint63, 53%uint63); (26%uint63, 27%uint63); (26%uint63, 28%uint63); (39%uint63, 54%uint63); (42%uint63, 55%uint63); (43%uint63, 56%uint63); (5%uint63, 15%uint63); (5%uint63, 16%uint63); (59%uint63, 31%uint63); (60%uint63, 32%uint63); (61%uint63, 33%uint63); (62%uint63, 41%uint63); (50%uint63, 57%uint63); (51%uint63, 58%uint63); (51%uint63, 58%uint63); (63%uint63, 47%uint63); (63%uint63, 48%uint63); (63%uint63, 48%uint63); (29%uint63, 25%uint63); (5%uint63, 7%uint63); (34%uint63, 25%uint63); (38%uint63, 25%uint63); (5%uint63, 10%uint63); (5%uint63, 17%uint63); (26%uint63, 35%uint63); (26%uint63, 36%uint63); (26%uint63, 37%uint63); (5%uint63, 11%uint63); (44%uint63, 25%uint63); (45%uint63, 25%uint63); (46%uint63, 25%uint63); (5%uint63, 12%uint63); (5%uint63, 18%uint63); (52%uint63, 25%uint63); (26%uint63, 40%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (52%uint63, 25%uint63); (5%uint63, 24%uint63); (5%uint63, 24%uint63); (5%uint63, 21%uint63); (26%uint63, 28%uint63); (26%uint63, 28%uint63); (26%uint63, 28%uint63); (26%uint63, 28%uint63); (26%uint63, 28%uint63); (26%uint63, 28%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63); (5%uint63, 16%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (11%uint63, 8%uint63); (12%uint63, 9%uint63); (26%uint63, 25%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (31%uint63, 53%uint63); (26%uint63, 28%uint63); (26%uint63, 29%uint63); (39%uint63, 54%uint63); (5%uint63, 13%uint63); (5%uint63, 14%uint63); (57%uint63, 36%uint63); (58%uint63, 37%uint63); (59%uint63, 38%uint63); (43%uint63, 55%uint63); (45%uint63, 56%uint63); (62%uint63, 41%uint63); (50%uint63, 60%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (63%uint63, 47%uint63); (63%uint63, 48%uint63); (63%uint63, 48%uint63); (27%uint63, 25%uint63); (5%uint63, 7%uint63); (5%uint63, 10%uint63); (30%uint63, 25%uint63); (32%uint63, 25%uint63); (5%uint63, 16%uint63); (5%uint63, 15%uint63); (5%uint63, 17%uint63); (42%uint63, 25%uint63); (44%uint63, 25%uint63); (46%uint63, 25%uint63); (26%uint63, 33%uint63); (26%uint63, 34%uint63); (26%uint63, 35%uint63); (5%uint63, 18%uint63); (52%uint63, 25%uint63); (26%uint63, 40%uint63); (5%uint63, 19%uint63); (5%uint63, 22%uint63); (5%uint63, 20%uint63); (5%uint63, 23%uint63); (5%uint63, 21%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (52%uint63, 25%uint63); (5%uint63, 24%uint63); (5%uint63, 24%uint63); (5%uint63, 21%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63); (26%uint63, 29%uint63); (26%uint63, 29%uint63); (5%uint63, 14%uint63); (5%uint63, 14%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 60%uint63); (7%uint63, 61%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 61%uint63); (11%uint63, 61%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 61%uint63); (13%uint63, 61%uint63); (18%uint63, 61%uint63); (19%uint63, 61%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 61%uint63); (44%uint63, 22%uint63); (47%uint63, 23%uint63); (49%uint63, 24%uint63); (51%uint63, 25%uint63); (53%uint63, 26%uint63); (55%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (46%uint63, 61%uint63); (48%uint63, 61%uint63); (50%uint63, 61%uint63); (52%uint63, 61%uint63); (54%uint63, 61%uint63); (56%uint63, 61%uint63); (56%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (4%uint63, 45%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (4%uint63, 45%uint63); (4%uint63, 30%uint63); (19%uint63, 61%uint63); (4%uint63, 37%uint63); (4%uint63, 31%uint63); (4%uint63, 38%uint63); (4%uint63, 32%uint63); (4%uint63, 39%uint63); (4%uint63, 33%uint63); (4%uint63, 41%uint63); (4%uint63, 34%uint63); (4%uint63, 42%uint63); (4%uint63, 35%uint63); (4%uint63, 42%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (4%uint63, 62%uint63); (44%uint63, 22%uint63); (44%uint63, 22%uint63); (40%uint63, 61%uint63); (43%uint63, 61%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (21%uint63, 3%uint63); (22%uint63, 4%uint63); (29%uint63, 5%uint63); (34%uint63, 6%uint63); (57%uint63, 7%uint63); (57%uint63, 8%uint63); (57%uint63, 9%uint63); (57%uint63, 10%uint63); (57%uint63, 10%uint63); (14%uint63, 17%uint63); (14%uint63, 18%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (22%uint63, 19%uint63); (22%uint63, 20%uint63); (21%uint63, 15%uint63); (21%uint63, 16%uint63); (29%uint63, 32%uint63); (29%uint63, 33%uint63); (13%uint63, 23%uint63); (13%uint63, 24%uint63); (14%uint63, 27%uint63); (14%uint63, 28%uint63); (22%uint63, 30%uint63); (22%uint63, 31%uint63); (21%uint63, 25%uint63); (21%uint63, 26%uint63); (13%uint63, 35%uint63); (29%uint63, 42%uint63); (29%uint63, 43%uint63); (60%uint63, 45%uint63); (61%uint63, 46%uint63); (13%uint63, 37%uint63); (14%uint63, 41%uint63); (22%uint63, 39%uint63); (14%uint63, 44%uint63); (22%uint63, 40%uint63); (29%uint63, 55%uint63); (29%uint63, 55%uint63); (21%uint63, 36%uint63); (61%uint63, 47%uint63); (61%uint63, 48%uint63); (21%uint63, 38%uint63); (57%uint63, 62%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (21%uint63, 58%uint63); (21%uint63, 59%uint63); (14%uint63, 44%uint63); (14%uint63, 44%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (61%uint63, 48%uint63); (22%uint63, 40%uint63); (13%uint63, 51%uint63); (22%uint63, 31%uint63); (22%uint63, 31%uint63); (13%uint63, 37%uint63); (13%uint63, 37%uint63); (57%uint63, 8%uint63); (57%uint63, 8%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_00 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1RF1LE_0RF0LC_---1RA_1LF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1LF1RE_0LF0RC_---1LA_1RF1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_01 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1RF1LE_0RF0LC_---1RA_1LG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1LF1RE_0LF0RC_---1LA_1RG1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_02 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1LC_1LE0RD_1RF1RA_---1RD_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1RC_1RE0LD_1LF1LA_---1LD_1RA0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_03 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LC0LD_---1LE_1LA0LG_0RG1RA_1LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_0RC0RD_---1RE_1RA0RG_0LG1LA_1RE0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0RC_1LE0RB_0LB0LA_1RA---_0LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD0LC_1RE0LB_0RB0RA_1LA---_0RD0RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD---_1LF0LE_1LA1RC_1RA0RD_0LD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD---_1RF0RE_1RA1LC_1LA0LD_0RD0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_0LA1LC_---0RF_1LF0RB_0LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_0RA1RC_---0LF_1RF0LB_0RD1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_0LA1LC_---0RF_1LF0RB_0RG0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_0RA1RC_---0LF_1RF0LB_0LG0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RG_1RE1RG_0LB---_1LA0RF_1LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0LG_1LE1LG_0RB---_1RA0LF_1RF0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_09 : ~halts (TM_from_str "1RB1RA_0LC---_1RG0LD_0LE0RG_1LF0RC_1RA1LE_1RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC---_1LG0RD_0RE0LG_1RF0LC_1LA1RE_1LE1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_10 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LC1LD_1LE0RF_1LA0LD_0RG1RD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LA_1RC1RD_1RE0LF_1RA0RD_0LG1LD_---1RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_11 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LD1LC_1RE1LF_0RF1RD_0RG0LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LA_1RD1RC_1LE1RF_0LF1LD_0LG0RB_---0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_12 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LE1LD_1LC0LE_1RF1LB_0RG1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LA_1RE1RD_1RC0RE_1LF1RB_0LG1LE_---0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_13 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RD1LC_1LB0LE_1RF1LD_0RG1LE_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LA_1LD1RC_1RB0RE_1LF1RD_0LG1RE_---0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_14 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RF0RD_1LE1RC_0LB1LE_1RG0LF_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LA_1LF0LD_1RE1LC_0RB1RE_1LG0RF_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_15 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD1LC_1RA1LE_1RE0RF_0RG1RD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LD_0RD1RC_1LA1RE_1LE0LF_0LG1LD_---0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_16 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LE1RD_1LC0RD_1LG0RF_0RG---_1LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LE_0RE1LD_1RC0LD_1RG0LF_0LG---_1RA0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_17 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LG1LD_0RE0LG_0RC1RF_1RD---_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1RG1RD_0LE0RG_0LC1LF_1LD---_0RA0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_18 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_0LA1RG_1RC1RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_0RA1LG_1LC1LA_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_19 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_0LF1RG_1RC1RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_0RF1LG_1LC1LA_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_20 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_0RC1RG_1RC1RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_0LC1LG_1LC1LA_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_21 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_1LB1RG_1RC1RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_1RB1LG_1LC1LA_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_22 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LB1LC_1RB1RG_1RC1RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC0LF_1LE1RD_1RB1RC_1LB1LG_1LC1LA_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_23 : ~halts (TM_from_str "1RB1RA_0LC1LD_1RD1LB_1RE0RA_0RG0LF_0LB1LF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1RD_1LD1RB_1LE0LA_0LG0RF_0RB1RF_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_24 : ~halts (TM_from_str "1RB1RA_0LC1RD_1RF1LD_1LE0RG_1LC1RE_1RA0RF_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LD_1LF1RD_1RE0LG_1RC1LE_1LA0LF_---1RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_25 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LB0RF_0RD0LE_1RD0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RB0LF_0LD0RE_1LD0LG_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_26 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LB0RF_0RD0LE_1RD1RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RB0LF_0LD0RE_1LD1LG_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_27 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RF1LD_1LE0LB_1LC0RA_0RE1RG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LE_1LF1RD_1RE0RB_1RC0LA_0LE1LG_---0LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_28 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1LD_1LC0LF_0RA0RG_1RB0RD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LF_1RE1RD_1RC0RF_0LA0LG_1LB0LD_---1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_29 : ~halts (TM_from_str "1RB1RA_0LC1RG_---0LD_1RE1LF_1RF0RE_0LA1LG_1LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0RC1LG_---0RD_1LE1RF_1LF0LE_0RA1RG_1RE1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_30 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0RG_1RE0LF_0LD0LG_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0LG_1LE0RF_0RD0RG_1RC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_31 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RE_1LE1LA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LE_1RE1RA_0RG0RF_0RE0LB_1RC1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_32 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_33 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD1RF_1LE0RG_0LF1LD_0RA0LE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0RA_1LD1LF_1RE0LG_0RF1RD_0LA0RE_---0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_34 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD0LF_1LB1RG_1LF1LC_1RG1LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD0RF_1RB1LG_1RF1RC_1LG1RA_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_35 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0RF_1LE1LD_1RF0LB_---0RG_1LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0LF_1RE1RD_1LF0RB_---0LG_1RC1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_36 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1RE_1LE---_1RG1LF_0LE0LB_1RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD1LE_1RE---_1LG1RF_0RE0RB_1LC0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_37 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LC0LD_0LE0RA_1RF1LB_0RF1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC0LB_1RC0RD_0RE0LA_1LF1RB_0LF1LG_---1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_38 : ~halts (TM_from_str "1RB1RA_0RC1LA_1LD0RF_0LE1LC_0RA0LC_1RG1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1RA_1RD0LF_0RE1RC_0LA0RC_1LG1LD_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_39 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RA_1LE0RG_0LA1LF_1LD1LC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LA_1RE0LG_0RA1RF_1RD1RC_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_40 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE0LF_0LA0RB_0LD0LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE0RF_0RA0LB_0RD0RC_1LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_41 : ~halts (TM_from_str "1RB1RA_0RC1RA_1LD0LC_0RE0RB_---1RF_0LG1RD_1LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LA_1RD0RC_0LE0LB_---1LF_0RG1LD_1RC1RG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_42 : ~halts (TM_from_str "1RB1RA_0RC1RA_1LD0RF_0LE1LC_0RA0LC_1RG1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LA_1RD0LF_0RE1RC_0LA0RC_1LG1LD_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_43 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RF_1LE0RG_0LF1LD_0RA0LE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD1LF_1RE0LG_0RF1RD_0LA0RE_---0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_44 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RA_0LE0RE_1RG0LF_0LE1LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LA_0RE0LE_1LG0RF_0RE1RC_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_45 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0LE_1LB0RE_1LF1LC_1RG0RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD0RE_1RB0LE_1RF1RC_1LG0LA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_46 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0LE_1LB1LD_1LF1LC_1RG0RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD0RE_1RB1RD_1RF1RC_1LG0LA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_064_47 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1LC1RF_1LC0LC_1RG---_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0RE_1RC1LF_1RC0RC_1LG---_0LB0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_48 : ~halts (TM_from_str "1RB1RA_1LB1RC_---1RD_1LE0LE_0LG0RF_1RA1LD_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RB1LC_---1LD_1RE0RE_0RG0LF_1LA1RD_1RF0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_49 : ~halts (TM_from_str "1RB1RA_1LC0LC_0LD0RD_1RE1LB_1RF1LA_0RA0RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0RC_0RD0LD_1LE1RB_1LF1RA_0LA0LG_---1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_50 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LE1RD_1RG1RC_0LF0RF_0LD0RB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0RE_1RE1LD_1LG1LC_0RF0LF_0RD0LB_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_51 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RF1RE_1RG0LB_0LE0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LF1LE_1LG0RB_0RE0LA_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_52 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RD0LB_0RF1RE_0RA0RB_0LC0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0RF_1LD0RB_0LF1LE_0LA0LB_0RC0LG_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_53 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RD0LB_1LG0RE_1LC1RF_0RG---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LD0RB_1RG0LE_1RC1LF_0LG---_1LE0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_54 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RD0LC_1LE0RD_0LF1LB_1RG---_1RG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LD0RC_1RE0LD_0RF1RB_1LG---_1LG1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_55 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF1LD_0LE1LG_1LC1LB_---1LA_0LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF1RD_0RE1RG_1RC1RB_---1RA_0RB1RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_56 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF1LD_0LE1LG_1LC1LB_---1RA_0LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF1RD_0RE1RG_1RC1RB_---1LA_0RB1RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_57 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF1LD_1LE0LG_0LB0RD_---1LA_1LB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF1RD_1RE0RG_0RB0LD_---1RA_1RB1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_58 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF1LD_1LE0LG_0LB0RD_---1RA_1LB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF1RD_1RE0RG_0RB0LD_---1LA_1RB1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_59 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LD_1LF1LB_0LB0RA_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RD_1RF1RB_0RB0LA_---1RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_60 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LD_1LF1LB_0LB0RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RD_1RF1RB_0RB0LA_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_61 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LD_1LF1LB_0LB0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RD_1RF1RB_0RB0LG_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_62 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LD_1LF1LB_0LB1LF_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RD_1RF1RB_0RB1RF_---1RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_63 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LD_1LF1LB_0LB1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RD_1RF1RB_0RB1RF_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_64 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LF_0RF1LB_0LB1LD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RF_0LF1RB_0RB1RD_---1RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_65 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG1LD_0LE1LF_0RF1LB_0LB1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG1RD_0RE1RF_0LF1RB_0RB1RD_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_66 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE1LD_0LB1LB_1RA1RF_0RG0LC_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RE1RD_0RB1RB_1LA1LF_0LG0RC_---1RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_67 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE1LD_0LB1LB_1RA1RF_0RG0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RE1RD_0RB1RB_1LA1LF_0LG0RC_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_68 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE1LD_0LB1LB_1RA1RF_1RG0LC_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RE1RD_0RB1RB_1LA1LF_1LG0RC_---1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_69 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE1RD_1LC0RD_1LG0RF_0RG---_1LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RE1LD_1RC0LD_1RG0LF_0LG---_1RA0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_70 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_1LB0RG_0LE1RF_0RD0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_1RA1RD_1RB0LG_0RE1LF_0LD0LA_---0RE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_71 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_1LB1RG_0LE1RF_0RD0RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_1RA1RD_1RB1LG_0RE1LF_0LD0LA_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_72 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB1LD_1LB1RG_0LE1RF_0RD0RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB1RD_1RB1LG_0RE1LF_0LD0LA_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_73 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RE1LD_1LB0RG_0LE1RF_0RD0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LE1RD_1RB0LG_0RE1LF_0LD0LA_---0RE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_74 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RE1LD_1LB1RG_0LE1RF_0RD0RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LE1RD_1RB1LG_0RE1LF_0LD0LA_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_75 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LB_0RE1LB_1LA0RG_0LC1RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RB_0LE1RB_1RA0LG_0RC1LE_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_76 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE1LD_0LC0LB_1RE1LB_0RG0RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RE1RD_0RC0RB_1LE1RB_0LG0LA_---1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_77 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0RD_---1LE_1LB1LF_0LE1RG_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA0LD_---1RE_1RB1RF_0RE1LG_0LD0LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_78 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LB_0RE0RA_1RA0LE_1LB1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD0RB_0LE0LA_1LA0RE_1RB1LG_---0LE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_79 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LB_1RE0RA_1LD0LA_1LB1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD0RB_1LE0LA_1RD0RA_1RB1LG_---1LE") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_80 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LB_1RE0RA_1LD1RB_1LB1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD0RB_1LE0LA_1RD1LB_1RB1LG_---1LE") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_81 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RC0LD_1LE0RA_1RA0LB_1RD1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LC0RD_1RE0LA_1LA0RB_1LD1LG_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_82 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LG0LD_1RE1RF_1LA---_1LG1LF_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RG0RD_1LE1LF_1RA---_1RG1RF_0LD0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_83 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LG0LD_1RE1RF_1RA---_1LG1LF_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RG0RD_1LE1LF_1LA---_1RG1RF_0LD0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_84 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE1LD_1LB0RF_0RD0RA_---0LG_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE1RD_1RB0LF_0LD0LA_---0RG_0RG1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_85 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE1LD_1LB1RF_0RD0RA_---0LB_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE1RD_1RB1LF_0LD0LA_---0RB_0RG1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_86 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RF0LD_0LE1LD_1LB0RG_---0RE_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1RB_1LF0RD_0RE1RD_1RB0LG_---0LE_1LC0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_87 : ~halts (TM_from_str "1RB1RA_1LC1LD_1RD0LB_1RG1LE_1RC1LF_0LC0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1RD_1LD0RB_1LG1RE_1LC1RF_0RC0LA_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_88 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RF1LD_1LE0LD_1LB0RA_---0RG_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LF1RD_1RE0RD_1RB0LA_---0LG_0LD1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_89 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD0RC_1RE0RG_1LB0LF_1RE0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD0LC_1LE0LG_1RB0RF_1LE0RE_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_90 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RF0LD_0RE0LB_1LB---_1RC0RG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1RF_1LF0RD_0LE0RB_1RB---_1LC0LG_1LA0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_91 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RE1LD_1LB1LF_---1RA_1LG0LD_0RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LC_0LE1RD_1RB1RF_---1LA_1RG0RD_0LF0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_92 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_1RE1LF_0LA0RG_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA0RD_1LE1RF_0RA0LG_1LG0RC_---0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_93 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_1RE1LF_1RB0RG_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA0RD_1LE1RF_1LB0LG_1LG0RC_---0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_94 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LE1LD_1LC0RF_1RA0RG_0RG0RB_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LD_1RE1RD_1RC0LF_1LA0LG_0LG0LB_---0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_064_95 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LE1LD_1LC0RF_1RA0RG_0RG0RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LD_1RE1RD_1RC0LF_1LA0LG_0LG0LB_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_96 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RB0RD_1RC1LE_0LD0LC_0LA0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LB0LD_1LC1RE_0RD0RC_0RA0LG_0RE---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_064_97 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LB_1LE0RE_1RA0LD_1LG0RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RB_1RE0LE_1LA0RD_1RG0LG_---1RC") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_064_98 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RC_0LG0LE_1RF0LF_1LE0RB_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LC_0RG0RE_1LF0RF_1RE0LB_0RA0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_064_99 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0LF_0LE0RA_1LC1LE_1RF0LG_0LC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LA_1LC---_1LD0RF_0RE0LA_1RC1RE_1LF0RG_0RC0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
