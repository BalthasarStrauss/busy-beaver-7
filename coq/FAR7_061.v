(* FAR7_061.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 61/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 6%uint63); (3%uint63, 34%uint63); (5%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (9%uint63, 36%uint63); (10%uint63, 37%uint63); (11%uint63, 38%uint63); (12%uint63, 6%uint63); (13%uint63, 6%uint63); (14%uint63, 6%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (18%uint63, 57%uint63); (19%uint63, 58%uint63); (20%uint63, 59%uint63); (21%uint63, 6%uint63); (22%uint63, 6%uint63); (23%uint63, 6%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (27%uint63, 59%uint63); (28%uint63, 59%uint63); (28%uint63, 59%uint63); (29%uint63, 6%uint63); (29%uint63, 6%uint63); (4%uint63, 26%uint63); (43%uint63, 6%uint63); (47%uint63, 6%uint63); (48%uint63, 6%uint63); (49%uint63, 6%uint63); (30%uint63, 34%uint63); (39%uint63, 38%uint63); (31%uint63, 34%uint63); (32%uint63, 34%uint63); (33%uint63, 34%uint63); (50%uint63, 6%uint63); (44%uint63, 38%uint63); (45%uint63, 38%uint63); (46%uint63, 38%uint63); (4%uint63, 35%uint63); (52%uint63, 6%uint63); (53%uint63, 6%uint63); (54%uint63, 6%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (4%uint63, 42%uint63); (4%uint63, 60%uint63); (49%uint63, 6%uint63); (4%uint63, 61%uint63); (4%uint63, 62%uint63); (4%uint63, 62%uint63); (49%uint63, 6%uint63); (49%uint63, 6%uint63); (51%uint63, 34%uint63); (55%uint63, 34%uint63); (56%uint63, 34%uint63); (20%uint63, 59%uint63); (20%uint63, 59%uint63); (20%uint63, 59%uint63); (46%uint63, 38%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (56%uint63, 4%uint63); (57%uint63, 5%uint63); (12%uint63, 7%uint63); (13%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (57%uint63, 14%uint63); (57%uint63, 16%uint63); (57%uint63, 19%uint63); (61%uint63, 21%uint63); (62%uint63, 23%uint63); (15%uint63, 27%uint63); (63%uint63, 29%uint63); (17%uint63, 28%uint63); (63%uint63, 32%uint63); (63%uint63, 34%uint63); (18%uint63, 31%uint63); (57%uint63, 30%uint63); (13%uint63, 35%uint63); (57%uint63, 33%uint63); (13%uint63, 36%uint63); (57%uint63, 37%uint63); (57%uint63, 38%uint63); (57%uint63, 38%uint63); (48%uint63, 6%uint63); (49%uint63, 6%uint63); (13%uint63, 41%uint63); (39%uint63, 45%uint63); (50%uint63, 6%uint63); (13%uint63, 42%uint63); (40%uint63, 46%uint63); (13%uint63, 44%uint63); (20%uint63, 6%uint63); (22%uint63, 6%uint63); (43%uint63, 47%uint63); (43%uint63, 47%uint63); (63%uint63, 51%uint63); (63%uint63, 52%uint63); (24%uint63, 6%uint63); (25%uint63, 6%uint63); (63%uint63, 52%uint63); (26%uint63, 6%uint63); (54%uint63, 6%uint63); (55%uint63, 6%uint63); (55%uint63, 6%uint63); (57%uint63, 19%uint63); (57%uint63, 19%uint63); (57%uint63, 19%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (26%uint63, 6%uint63); (57%uint63, 19%uint63); (57%uint63, 19%uint63); (56%uint63, 4%uint63); (56%uint63, 4%uint63); (63%uint63, 34%uint63); (63%uint63, 34%uint63); (63%uint63, 34%uint63); (56%uint63, 4%uint63); (56%uint63, 4%uint63); (56%uint63, 4%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (60%uint63, 4%uint63); (3%uint63, 32%uint63); (61%uint63, 5%uint63); (6%uint63, 44%uint63); (7%uint63, 45%uint63); (62%uint63, 8%uint63); (63%uint63, 9%uint63); (10%uint63, 46%uint63); (11%uint63, 47%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (43%uint63, 48%uint63); (52%uint63, 49%uint63); (53%uint63, 50%uint63); (54%uint63, 51%uint63); (54%uint63, 51%uint63); (63%uint63, 12%uint63); (63%uint63, 29%uint63); (63%uint63, 30%uint63); (63%uint63, 40%uint63); (63%uint63, 13%uint63); (63%uint63, 14%uint63); (63%uint63, 15%uint63); (63%uint63, 16%uint63); (63%uint63, 16%uint63); (63%uint63, 40%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (20%uint63, 47%uint63); (26%uint63, 47%uint63); (61%uint63, 33%uint63); (31%uint63, 32%uint63); (17%uint63, 45%uint63); (21%uint63, 45%uint63); (22%uint63, 45%uint63); (23%uint63, 45%uint63); (24%uint63, 45%uint63); (61%uint63, 34%uint63); (61%uint63, 35%uint63); (26%uint63, 47%uint63); (61%uint63, 36%uint63); (61%uint63, 37%uint63); (63%uint63, 28%uint63); (38%uint63, 32%uint63); (39%uint63, 32%uint63); (41%uint63, 32%uint63); (42%uint63, 32%uint63); (57%uint63, 32%uint63); (58%uint63, 32%uint63); (59%uint63, 32%uint63); (59%uint63, 32%uint63); (63%uint63, 28%uint63); (63%uint63, 28%uint63); (63%uint63, 28%uint63); (25%uint63, 45%uint63); (25%uint63, 45%uint63); (61%uint63, 55%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (60%uint63, 4%uint63); (60%uint63, 4%uint63); (60%uint63, 4%uint63); (60%uint63, 4%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (8%uint63, 22%uint63); (9%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (10%uint63, 24%uint63); (11%uint63, 25%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (15%uint63, 61%uint63); (16%uint63, 62%uint63); (18%uint63, 63%uint63); (4%uint63, 14%uint63); (4%uint63, 17%uint63); (20%uint63, 63%uint63); (4%uint63, 19%uint63); (20%uint63, 63%uint63); (4%uint63, 19%uint63); (42%uint63, 60%uint63); (44%uint63, 60%uint63); (45%uint63, 60%uint63); (46%uint63, 60%uint63); (47%uint63, 60%uint63); (43%uint63, 23%uint63); (48%uint63, 32%uint63); (49%uint63, 23%uint63); (50%uint63, 23%uint63); (51%uint63, 23%uint63); (52%uint63, 23%uint63); (56%uint63, 60%uint63); (58%uint63, 60%uint63); (59%uint63, 60%uint63); (59%uint63, 60%uint63); (57%uint63, 23%uint63); (57%uint63, 23%uint63); (53%uint63, 33%uint63); (54%uint63, 34%uint63); (55%uint63, 35%uint63); (55%uint63, 35%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (4%uint63, 13%uint63); (4%uint63, 38%uint63); (4%uint63, 39%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (4%uint63, 13%uint63); (4%uint63, 13%uint63); (4%uint63, 13%uint63); (4%uint63, 36%uint63); (4%uint63, 41%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (42%uint63, 60%uint63); (47%uint63, 60%uint63); (47%uint63, 60%uint63); (47%uint63, 60%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 50%uint63); (41%uint63, 21%uint63); (2%uint63, 54%uint63); (60%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (42%uint63, 21%uint63); (62%uint63, 21%uint63); (43%uint63, 21%uint63); (62%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 38%uint63); (49%uint63, 21%uint63); (2%uint63, 38%uint63); (51%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (33%uint63, 22%uint63); (35%uint63, 23%uint63); (49%uint63, 24%uint63); (51%uint63, 25%uint63); (53%uint63, 26%uint63); (55%uint63, 27%uint63); (57%uint63, 28%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (37%uint63, 21%uint63); (19%uint63, 21%uint63); (54%uint63, 21%uint63); (2%uint63, 41%uint63); (54%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (42%uint63, 21%uint63); (2%uint63, 61%uint63); (44%uint63, 21%uint63); (2%uint63, 62%uint63); (46%uint63, 21%uint63); (2%uint63, 63%uint63); (48%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 45%uint63); (2%uint63, 63%uint63); (2%uint63, 47%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 31%uint63); (2%uint63, 58%uint63); (50%uint63, 21%uint63); (2%uint63, 60%uint63); (52%uint63, 21%uint63); (2%uint63, 60%uint63); (52%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (44%uint63, 25%uint63); (46%uint63, 26%uint63); (47%uint63, 27%uint63); (48%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (2%uint63, 31%uint63); (57%uint63, 21%uint63); (2%uint63, 33%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 53%uint63); (2%uint63, 61%uint63); (2%uint63, 54%uint63); (2%uint63, 62%uint63); (2%uint63, 55%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (30%uint63, 21%uint63); (32%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (49%uint63, 21%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (52%uint63, 26%uint63); (54%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (46%uint63, 21%uint63); (59%uint63, 21%uint63); (47%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (49%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 32%uint63); (2%uint63, 31%uint63); (2%uint63, 33%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 40%uint63); (2%uint63, 38%uint63); (2%uint63, 41%uint63); (2%uint63, 39%uint63); (2%uint63, 42%uint63); (19%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (2%uint63, 60%uint63); (34%uint63, 21%uint63); (2%uint63, 62%uint63); (35%uint63, 21%uint63); (35%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 34%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (45%uint63, 62%uint63); (46%uint63, 63%uint63); (47%uint63, 63%uint63); (51%uint63, 63%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (54%uint63, 63%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (13%uint63, 33%uint63); (13%uint63, 37%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 39%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 52%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (15%uint63, 5%uint63); (15%uint63, 5%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (50%uint63, 4%uint63); (51%uint63, 4%uint63); (52%uint63, 4%uint63); (53%uint63, 4%uint63); (54%uint63, 4%uint63); (55%uint63, 4%uint63); (55%uint63, 4%uint63); (13%uint63, 36%uint63); (13%uint63, 37%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 39%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 47%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 49%uint63); (11%uint63, 29%uint63); (60%uint63, 7%uint63); (61%uint63, 7%uint63); (62%uint63, 7%uint63); (11%uint63, 27%uint63); (11%uint63, 27%uint63); (11%uint63, 27%uint63); (56%uint63, 9%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_061_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_0RG1RA_0LA0RF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_0LG1LA_0RA0LF_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_1LA0LA_1RG1RA_0LA0RF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_1RA0RA_1LG1LA_0RA0LF_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LC1LA_---1RE_1LA0RE_1RG0LA_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RC1RA_---1LE_1RA0LE_1LG0RA_1LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LC1LA_1RG0RE_1LF0LB_0LA0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RC1RA_1LG0LE_1RF0RB_0RA0LF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LC1LA_1RG0RE_1RF0LB_0LA0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RC1RA_1LG0LE_1LF0RB_0RA0LF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF0LD_1RE0LE_0LA1RG_1RA0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF0RD_1LE0RE_0RA1LG_1LA0RB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LC1LA_---1RE_1LA0RE_1RG0LA_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RC1RA_---1LE_1RA0LE_1LG0RA_1LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LD1LB_0RE0RF_---1RB_0LG1LF_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RD1RB_0LE0LF_---1LB_0RG1RF_1RA1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0RG0RC_0LA1LE_0LB0LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0LG0LC_0RA1RE_0RB0RE_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0LB1RE_1RC0RF_0RG1RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0LD_0RB1LE_1LC0LF_0LG1LG_---0RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1LA1RC_---1RF_0RG1LB_0RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1RA1LC_---1LF_0LG1RB_0LB0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_20 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1LA0LB_1RA0RG_1RC0RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RD_1RA0RB_1LA0LG_1LC0LF_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LF1LD_1RB1LC_0RG1RD_0LA0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RF1RD_1LB1RC_0LG1LD_0RA0RB_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_22 : ~halts (TM_from_str "1RB1LF_1LC0RF_---0LD_1LE0LA_1LA1LD_1RG1RG_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_---0RD_1RE0RA_1RA1RD_1LG1LG_0LC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_23 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD1RC_1LA0LE_1RD0LD_1LD0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD1LC_1RA0RE_1LD0RD_1RD0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_24 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD0LC_1LE1RA_---0LB_1RG0LD_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD0RC_1RE1LA_---0RB_1LG0RD_0LC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_25 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1LB_1RE0RD_1LA0RB_1RG0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD1RB_1LE0LD_1RA0LB_1LG0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_061_26 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RE1LD_0LC0LB_0RA0LE_0RG1RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_1LE1RD_0RC0RB_0LA0RE_0LG1LC_---0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_27 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RE1LD_0LC0LB_0RA0LE_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LF_1LE1RD_0RC0RB_0LA0RE_1LG1LC_---0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_28 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LF1LD_0RE0RB_1LA1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_0RF1RD_0LE0LB_1RA1LE_1RE0RA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_29 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RC1LD_0RE0RB_1LA1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LC1RD_0LE0LB_1RA1LE_1RE0RA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_30 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RE1LD_0RE0RB_1LA1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LE1RD_0LE0LB_1RA1LE_1RE0RA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_31 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LE0RF_0LF0RE_1RA0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0RE0LF_0RF0LE_1LA0RC_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_32 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE1LD_0LC0LE_0RA0RC_1RF1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LE1RD_0RC0RE_0LA0LC_1LF1LE_0RD---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_33 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RG0RD_1LF0RE_1RF1LC_1LA0LD_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LG0LD_1RF0LE_1LF1RC_1RA0RD_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_34 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_0RA0RE_1RF1RG_0RC1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD0RB_0LA0LE_1LF1LG_0LC1LE_0LE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_35 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE1RD_1LA0LB_1RG1RC_1RD0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1RD_1LE1LD_1RA0RB_1LG1LC_1LD0LF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_36 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RD0LB_0RA1RE_1RD1RG_0RC0RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1RF_1LD0RB_0LA1LE_1LD1LG_0LC0LE_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_061_37 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LE1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RE1LG_---0LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_38 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LF0RD_---1RE_0RF0RG_1LG0RC_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RF0LD_---1LE_0LF0LG_1RG0LC_1RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_39 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LF1RD_1RF1LE_1LB0LD_1LD0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LC_1RF1LD_1LF1RE_1RB0RD_1RD0LG_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_40 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0RA_0LD1RG_0LA1LD_0RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA0LA_0RD1LG_0RA1RD_0LB1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_41 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0RE_1RD1RG_1LD0LA_1RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA0LE_1LD1LG_1RD0RA_1LC0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_42 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1LD_1LA0RE_0RG1RA_1LC0RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1RD_1RA0LE_0LG1LA_1RC0LG_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_43 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LE---_0RB1RA_1LG0RC_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RE---_0LB1LA_1RG0LC_1RA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_44 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LE1LD_0LC0RB_1RF0LD_1RG---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1RC1LF_0RE1RD_0RC0LB_1LF0RD_1LG---_0LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_45 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LA_1RE1RG_0LA0RD_0LA0LE_1RD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RA_1LE1LG_0RA0LD_0RA0RE_1LD0LB") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_46 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RB_1LG0RE_1RF1RE_0RD0LG_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LB_1RG0LE_1LF1LE_0LD0RG_0RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_47 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0RA0LC_1LC0RG_1RE0LE_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0LA0RC_1RC0LG_1LE0RE_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_48 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LG_1RE0RG_1LF0LA_0LA0LE_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RG_1LE0LG_1RF0RA_0RA0RE_0LE0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_49 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RG_1LE0RA_1LC0RF_0LG1LD_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LG_1RE0LA_1RC0LF_0RG1RD_0RD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_50 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RG_0LB1LE_1RD1RB_1LB1LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LG_0RB1RE_1LD1LB_1RB1RC_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_061_51 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RC_1RE0RF_1LF---_1LB1LG_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LC_1LE0LF_1RF---_1RB1RG_1LB0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_52 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LD_1RE0RG_1LA1RA_0LA0RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RD_1LE0LG_1RA1LA_0RA0LE_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_53 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LF_1RE---_1LA1RA_0LA0RG_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RF_1LE---_1RA1LA_0RA0LG_1LB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_54 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LG_1RE---_1LA1RA_0LA0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RG_1LE---_1RA1LA_0RA0LE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_55 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LG_1RE---_1LA1RA_0LA0RE_1RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RG_1LE---_1RA1LA_0RA0LE_1LB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_56 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD1LD_1RE0RG_1LA1RA_0LA0RE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD1RD_1LE0LG_1RA1LA_0RA0LE_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_57 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RC_---0RA_0LA0LG_1RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0LB_1RE0LC_---0LA_0RA0RG_1LC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_58 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RG_1RE1RB_1LB0LF_1LD0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LG_1LE1LB_1RB0RF_1RD0RA_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_59 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RG_1RE1RB_1LB1LD_1LD0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LG_1LE1LB_1RB1RD_1RD0RA_0LD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_061_60 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RG_1RE1RB_1LE0LF_1LD0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LG_1LE1LB_1RE0RF_1RD0RA_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_61 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LD_1RE0RB_1LB1RG_1LA1LC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RD_1LE0LB_1RB1LG_1RA1RC_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_62 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LE_0RE0RB_1RF0RG_1LA1LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RE_0LE0LB_1LF0LG_1RA1RC_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_63 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LG_0RE0RB_1RF---_1LA1LC_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RG_0LE0LB_1LF---_1RA1RC_1LF0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_64 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0LA0LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0RA0RB_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_65 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0LA0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0RA0RB_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_66 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0LA0LB_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0RA0RB_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_67 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0LA0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0RA0RB_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_68 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0LA0LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0RA0RB_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_69 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0RG0LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0LG0RB_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_70 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_0RG0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_0LG0RB_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_71 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA0RG_1RG0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA0LG_1LG0RB_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_72 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LD_0LA1RG_0LA0LB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RD_0RA1LG_0RA0RB_---1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_73 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LA0LB_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RA0RB_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_74 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LA0LB_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RA0RB_1RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_75 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LA0LB_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RA0RB_1RG0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_76 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LA0LB_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RA0RB_1RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_77 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LG0LB_1LB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RG0RB_1RB1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_78 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LG0LB_1LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RG0RB_1RB1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_79 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0RG0LB_1LB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0LG0RB_1RB0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_80 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_0RG0LB_1LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_0LG0RB_1RB1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_81 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_1RD0LB_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_1LD0RB_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_82 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RE_1LE0LG_0LA---_1RD0LB_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LE_1RE0RG_0RA---_1LD0RB_1RB0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_83 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1LD0LE_1LB1RA_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1RD0RE_1RB1LA_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_84 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1LE0LD_0LA0LA_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1RE0RD_0RA0RA_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_85 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1LE0LD_0LA0RA_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1RE0RD_0RA0LA_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_86 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1LE0LD_0RA0LA_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1RE0RD_0LA0RA_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_87 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1LE0LD_0RA0RA_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1RE0RD_0LA0LA_0RA0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_88 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1RE0LE_1LB1LF_0LE0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1LE0RE_1RB1RF_0RE0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_89 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RG_1RE0LE_1LB1RG_0LE0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LG_1LE0RE_1RB1LG_0RE0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_90 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RB_1RE0LE_1LB1RG_0LE0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LB_1LE0RE_1RB1LG_0RE0RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_91 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LD0LE_1LB1RA_0LA0LB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RD0RE_1RB1LA_0RA0RB_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_92 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LD0LE_1LB1RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RD0RE_1RB1LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_93 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LE0LD_0LA0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RE0RD_0RA0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_94 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LE0LD_0LA0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RE0RD_0RA0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_95 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LE0LD_0RA0LA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RE0RD_0LA0RA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_96 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LE0LD_0RA0RA_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RE0RD_0LA0LA_0RA0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_97 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1LE0LE_1LB---_0LA0LB_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1RE0RE_1RB---_0RA0RB_1LC1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_061_98 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_1RE0LE_1LB1LF_0LE0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_1LE0RE_1RB1RF_0RE0RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_061_99 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1LE_1LA1LC_0LC0LB_1RG0RC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1RE_1RA1RC_0RC0RB_1LG0LC_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
