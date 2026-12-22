(* FAR7_076.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 76/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (30%uint63, 4%uint63); (57%uint63, 5%uint63); (57%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (26%uint63, 12%uint63); (27%uint63, 13%uint63); (57%uint63, 25%uint63); (6%uint63, 18%uint63); (39%uint63, 14%uint63); (40%uint63, 15%uint63); (30%uint63, 16%uint63); (30%uint63, 17%uint63); (57%uint63, 21%uint63); (57%uint63, 22%uint63); (27%uint63, 52%uint63); (44%uint63, 23%uint63); (45%uint63, 24%uint63); (57%uint63, 36%uint63); (57%uint63, 37%uint63); (40%uint63, 28%uint63); (40%uint63, 29%uint63); (57%uint63, 54%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (30%uint63, 32%uint63); (30%uint63, 33%uint63); (6%uint63, 31%uint63); (27%uint63, 56%uint63); (57%uint63, 34%uint63); (57%uint63, 35%uint63); (57%uint63, 46%uint63); (57%uint63, 47%uint63); (57%uint63, 25%uint63); (57%uint63, 25%uint63); (45%uint63, 42%uint63); (6%uint63, 18%uint63); (6%uint63, 18%uint63); (45%uint63, 43%uint63); (40%uint63, 50%uint63); (40%uint63, 51%uint63); (6%uint63, 38%uint63); (6%uint63, 41%uint63); (57%uint63, 25%uint63); (57%uint63, 25%uint63); (45%uint63, 59%uint63); (45%uint63, 60%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (40%uint63, 63%uint63); (27%uint63, 56%uint63); (57%uint63, 54%uint63); (27%uint63, 56%uint63); (40%uint63, 63%uint63); (6%uint63, 31%uint63); (45%uint63, 24%uint63); (40%uint63, 51%uint63); (40%uint63, 51%uint63); (57%uint63, 47%uint63); (45%uint63, 24%uint63); (30%uint63, 17%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (15%uint63, 3%uint63); (4%uint63, 38%uint63); (5%uint63, 39%uint63); (17%uint63, 10%uint63); (18%uint63, 13%uint63); (27%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 29%uint63); (47%uint63, 40%uint63); (34%uint63, 36%uint63); (35%uint63, 37%uint63); (48%uint63, 41%uint63); (35%uint63, 37%uint63); (15%uint63, 16%uint63); (6%uint63, 39%uint63); (15%uint63, 19%uint63); (15%uint63, 20%uint63); (7%uint63, 39%uint63); (8%uint63, 39%uint63); (62%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (9%uint63, 39%uint63); (11%uint63, 39%uint63); (12%uint63, 39%uint63); (15%uint63, 24%uint63); (14%uint63, 39%uint63); (63%uint63, 45%uint63); (15%uint63, 25%uint63); (15%uint63, 26%uint63); (14%uint63, 39%uint63); (15%uint63, 28%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (63%uint63, 46%uint63); (63%uint63, 46%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (59%uint63, 49%uint63); (60%uint63, 50%uint63); (51%uint63, 41%uint63); (52%uint63, 41%uint63); (60%uint63, 53%uint63); (60%uint63, 56%uint63); (54%uint63, 41%uint63); (60%uint63, 57%uint63); (60%uint63, 58%uint63); (55%uint63, 41%uint63); (61%uint63, 41%uint63); (61%uint63, 41%uint63); (15%uint63, 20%uint63); (15%uint63, 20%uint63); (60%uint63, 58%uint63); (60%uint63, 50%uint63); (60%uint63, 50%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 15%uint63); (18%uint63, 3%uint63); (5%uint63, 35%uint63); (25%uint63, 6%uint63); (28%uint63, 8%uint63); (7%uint63, 35%uint63); (28%uint63, 10%uint63); (9%uint63, 35%uint63); (28%uint63, 12%uint63); (11%uint63, 35%uint63); (28%uint63, 14%uint63); (13%uint63, 35%uint63); (28%uint63, 17%uint63); (16%uint63, 35%uint63); (36%uint63, 26%uint63); (28%uint63, 19%uint63); (20%uint63, 35%uint63); (42%uint63, 21%uint63); (22%uint63, 35%uint63); (28%uint63, 23%uint63); (24%uint63, 35%uint63); (28%uint63, 23%uint63); (22%uint63, 35%uint63); (52%uint63, 49%uint63); (43%uint63, 21%uint63); (37%uint63, 26%uint63); (38%uint63, 26%uint63); (44%uint63, 21%uint63); (30%uint63, 35%uint63); (60%uint63, 54%uint63); (63%uint63, 56%uint63); (63%uint63, 57%uint63); (31%uint63, 35%uint63); (32%uint63, 35%uint63); (36%uint63, 27%uint63); (25%uint63, 39%uint63); (25%uint63, 40%uint63); (25%uint63, 41%uint63); (45%uint63, 35%uint63); (47%uint63, 35%uint63); (48%uint63, 35%uint63); (42%uint63, 29%uint63); (42%uint63, 33%uint63); (42%uint63, 34%uint63); (28%uint63, 10%uint63); (28%uint63, 17%uint63); (28%uint63, 10%uint63); (28%uint63, 10%uint63); (9%uint63, 35%uint63); (28%uint63, 17%uint63); (28%uint63, 17%uint63); (44%uint63, 21%uint63); (38%uint63, 26%uint63); (9%uint63, 35%uint63); (38%uint63, 26%uint63); (9%uint63, 35%uint63); (9%uint63, 35%uint63); (62%uint63, 35%uint63); (38%uint63, 26%uint63); (44%uint63, 21%uint63); (38%uint63, 26%uint63); (63%uint63, 57%uint63); (44%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (15%uint63, 3%uint63); (4%uint63, 21%uint63); (5%uint63, 44%uint63); (24%uint63, 6%uint63); (25%uint63, 7%uint63); (8%uint63, 44%uint63); (10%uint63, 44%uint63); (50%uint63, 9%uint63); (12%uint63, 44%uint63); (51%uint63, 11%uint63); (13%uint63, 44%uint63); (55%uint63, 14%uint63); (56%uint63, 16%uint63); (17%uint63, 44%uint63); (33%uint63, 19%uint63); (20%uint63, 44%uint63); (56%uint63, 18%uint63); (23%uint63, 44%uint63); (26%uint63, 44%uint63); (56%uint63, 22%uint63); (39%uint63, 42%uint63); (23%uint63, 44%uint63); (56%uint63, 22%uint63); (34%uint63, 19%uint63); (35%uint63, 19%uint63); (49%uint63, 63%uint63); (52%uint63, 63%uint63); (57%uint63, 63%uint63); (58%uint63, 63%uint63); (27%uint63, 44%uint63); (28%uint63, 44%uint63); (29%uint63, 44%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (53%uint63, 44%uint63); (59%uint63, 44%uint63); (60%uint63, 44%uint63); (24%uint63, 36%uint63); (24%uint63, 37%uint63); (24%uint63, 38%uint63); (40%uint63, 42%uint63); (41%uint63, 42%uint63); (39%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 44%uint63); (13%uint63, 44%uint63); (13%uint63, 44%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (50%uint63, 9%uint63); (58%uint63, 63%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (35%uint63, 19%uint63); (50%uint63, 9%uint63); (50%uint63, 9%uint63); (58%uint63, 63%uint63); (58%uint63, 63%uint63); (10%uint63, 44%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (16%uint63, 3%uint63); (4%uint63, 20%uint63); (5%uint63, 36%uint63); (26%uint63, 6%uint63); (29%uint63, 7%uint63); (8%uint63, 36%uint63); (9%uint63, 36%uint63); (29%uint63, 10%uint63); (29%uint63, 12%uint63); (11%uint63, 36%uint63); (29%uint63, 14%uint63); (13%uint63, 36%uint63); (29%uint63, 17%uint63); (15%uint63, 36%uint63); (29%uint63, 19%uint63); (40%uint63, 21%uint63); (18%uint63, 36%uint63); (29%uint63, 23%uint63); (22%uint63, 36%uint63); (35%uint63, 33%uint63); (24%uint63, 36%uint63); (29%uint63, 23%uint63); (22%uint63, 36%uint63); (47%uint63, 45%uint63); (57%uint63, 48%uint63); (43%uint63, 21%uint63); (58%uint63, 49%uint63); (59%uint63, 50%uint63); (44%uint63, 21%uint63); (25%uint63, 36%uint63); (27%uint63, 36%uint63); (28%uint63, 36%uint63); (37%uint63, 33%uint63); (38%uint63, 33%uint63); (26%uint63, 39%uint63); (35%uint63, 34%uint63); (26%uint63, 41%uint63); (26%uint63, 42%uint63); (56%uint63, 36%uint63); (40%uint63, 30%uint63); (61%uint63, 36%uint63); (62%uint63, 36%uint63); (40%uint63, 31%uint63); (40%uint63, 32%uint63); (9%uint63, 36%uint63); (59%uint63, 50%uint63); (44%uint63, 21%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (59%uint63, 50%uint63); (55%uint63, 36%uint63); (59%uint63, 50%uint63); (46%uint63, 36%uint63); (29%uint63, 17%uint63); (29%uint63, 10%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (55%uint63, 36%uint63); (29%uint63, 10%uint63); (29%uint63, 10%uint63); (55%uint63, 36%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (11%uint63, 3%uint63); (17%uint63, 38%uint63); (11%uint63, 12%uint63); (11%uint63, 14%uint63); (6%uint63, 9%uint63); (11%uint63, 15%uint63); (6%uint63, 10%uint63); (8%uint63, 4%uint63); (8%uint63, 5%uint63); (6%uint63, 13%uint63); (22%uint63, 45%uint63); (8%uint63, 7%uint63); (23%uint63, 47%uint63); (27%uint63, 47%uint63); (11%uint63, 19%uint63); (6%uint63, 18%uint63); (8%uint63, 16%uint63); (33%uint63, 47%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (11%uint63, 31%uint63); (8%uint63, 20%uint63); (8%uint63, 21%uint63); (6%uint63, 28%uint63); (8%uint63, 24%uint63); (35%uint63, 47%uint63); (36%uint63, 47%uint63); (36%uint63, 47%uint63); (11%uint63, 31%uint63); (6%uint63, 34%uint63); (8%uint63, 32%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (8%uint63, 32%uint63); (60%uint63, 39%uint63); (62%uint63, 40%uint63); (62%uint63, 40%uint63); (62%uint63, 40%uint63); (62%uint63, 40%uint63); (8%uint63, 32%uint63); (62%uint63, 40%uint63); (60%uint63, 41%uint63); (62%uint63, 40%uint63); (60%uint63, 42%uint63); (8%uint63, 61%uint63); (27%uint63, 47%uint63); (8%uint63, 63%uint63); (27%uint63, 47%uint63); (8%uint63, 63%uint63); (58%uint63, 47%uint63); (8%uint63, 63%uint63); (58%uint63, 47%uint63); (8%uint63, 63%uint63); (8%uint63, 63%uint63); (6%uint63, 43%uint63); (62%uint63, 40%uint63); (6%uint63, 18%uint63); (11%uint63, 49%uint63); (6%uint63, 18%uint63); (11%uint63, 51%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (48%uint63, 4%uint63); (49%uint63, 5%uint63); (15%uint63, 7%uint63); (16%uint63, 8%uint63); (10%uint63, 6%uint63); (12%uint63, 6%uint63); (14%uint63, 6%uint63); (20%uint63, 17%uint63); (49%uint63, 9%uint63); (23%uint63, 18%uint63); (49%uint63, 11%uint63); (24%uint63, 19%uint63); (49%uint63, 13%uint63); (61%uint63, 27%uint63); (62%uint63, 28%uint63); (41%uint63, 6%uint63); (43%uint63, 6%uint63); (44%uint63, 6%uint63); (62%uint63, 29%uint63); (51%uint63, 36%uint63); (52%uint63, 37%uint63); (62%uint63, 30%uint63); (62%uint63, 31%uint63); (56%uint63, 47%uint63); (56%uint63, 47%uint63); (16%uint63, 32%uint63); (16%uint63, 35%uint63); (16%uint63, 42%uint63); (16%uint63, 45%uint63); (16%uint63, 46%uint63); (33%uint63, 6%uint63); (49%uint63, 21%uint63); (49%uint63, 22%uint63); (34%uint63, 6%uint63); (50%uint63, 6%uint63); (53%uint63, 6%uint63); (49%uint63, 25%uint63); (49%uint63, 26%uint63); (49%uint63, 26%uint63); (49%uint63, 57%uint63); (38%uint63, 6%uint63); (49%uint63, 58%uint63); (49%uint63, 59%uint63); (39%uint63, 6%uint63); (40%uint63, 6%uint63); (53%uint63, 6%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (49%uint63, 60%uint63); (62%uint63, 54%uint63); (62%uint63, 55%uint63); (49%uint63, 60%uint63); (16%uint63, 46%uint63); (16%uint63, 46%uint63); (62%uint63, 55%uint63); (63%uint63, 19%uint63); (63%uint63, 19%uint63); (63%uint63, 19%uint63); (63%uint63, 19%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (62%uint63, 31%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (45%uint63, 22%uint63); (47%uint63, 23%uint63); (49%uint63, 24%uint63); (51%uint63, 25%uint63); (53%uint63, 26%uint63); (55%uint63, 27%uint63); (56%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (2%uint63, 31%uint63); (15%uint63, 21%uint63); (2%uint63, 33%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (17%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 37%uint63); (30%uint63, 21%uint63); (2%uint63, 38%uint63); (32%uint63, 21%uint63); (2%uint63, 39%uint63); (35%uint63, 21%uint63); (2%uint63, 40%uint63); (36%uint63, 21%uint63); (2%uint63, 41%uint63); (36%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (49%uint63, 23%uint63); (51%uint63, 24%uint63); (54%uint63, 25%uint63); (55%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (59%uint63, 21%uint63); (2%uint63, 46%uint63); (63%uint63, 21%uint63); (2%uint63, 46%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 37%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 38%uint63); (2%uint63, 35%uint63); (2%uint63, 39%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (2%uint63, 60%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 61%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (51%uint63, 27%uint63); (54%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 34%uint63); (33%uint63, 21%uint63); (2%uint63, 36%uint63); (42%uint63, 21%uint63); (39%uint63, 21%uint63); (43%uint63, 21%uint63); (40%uint63, 21%uint63); (43%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (40%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 53%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 30%uint63); (2%uint63, 62%uint63); (2%uint63, 32%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 35%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (2%uint63, 63%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (52%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (17%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 4%uint63); (20%uint63, 5%uint63); (35%uint63, 6%uint63); (36%uint63, 7%uint63); (37%uint63, 8%uint63); (38%uint63, 9%uint63); (53%uint63, 10%uint63); (53%uint63, 10%uint63); (17%uint63, 21%uint63); (17%uint63, 22%uint63); (17%uint63, 23%uint63); (17%uint63, 24%uint63); (17%uint63, 25%uint63); (16%uint63, 11%uint63); (16%uint63, 12%uint63); (16%uint63, 13%uint63); (16%uint63, 14%uint63); (16%uint63, 15%uint63); (18%uint63, 47%uint63); (18%uint63, 48%uint63); (18%uint63, 49%uint63); (18%uint63, 50%uint63); (18%uint63, 51%uint63); (17%uint63, 44%uint63); (17%uint63, 45%uint63); (17%uint63, 46%uint63); (17%uint63, 46%uint63); (20%uint63, 39%uint63); (20%uint63, 40%uint63); (20%uint63, 41%uint63); (20%uint63, 42%uint63); (20%uint63, 43%uint63); (16%uint63, 26%uint63); (16%uint63, 27%uint63); (16%uint63, 28%uint63); (16%uint63, 29%uint63); (35%uint63, 61%uint63); (35%uint63, 62%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (18%uint63, 60%uint63); (19%uint63, 30%uint63); (19%uint63, 31%uint63); (19%uint63, 32%uint63); (19%uint63, 33%uint63); (19%uint63, 34%uint63); (20%uint63, 43%uint63); (16%uint63, 29%uint63); (38%uint63, 9%uint63); (38%uint63, 9%uint63); (37%uint63, 54%uint63); (37%uint63, 55%uint63); (37%uint63, 55%uint63); (19%uint63, 52%uint63); (19%uint63, 52%uint63); (36%uint63, 56%uint63); (36%uint63, 57%uint63); (36%uint63, 58%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (43%uint63, 8%uint63); (44%uint63, 9%uint63); (10%uint63, 50%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (45%uint63, 11%uint63); (16%uint63, 52%uint63); (17%uint63, 54%uint63); (5%uint63, 7%uint63); (20%uint63, 56%uint63); (45%uint63, 14%uint63); (45%uint63, 15%uint63); (25%uint63, 56%uint63); (26%uint63, 56%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (45%uint63, 19%uint63); (28%uint63, 56%uint63); (5%uint63, 18%uint63); (29%uint63, 56%uint63); (29%uint63, 56%uint63); (45%uint63, 21%uint63); (45%uint63, 22%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (45%uint63, 22%uint63); (5%uint63, 27%uint63); (5%uint63, 27%uint63); (51%uint63, 46%uint63); (53%uint63, 47%uint63); (55%uint63, 48%uint63); (57%uint63, 49%uint63); (59%uint63, 58%uint63); (59%uint63, 58%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (5%uint63, 34%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (5%uint63, 3%uint63); (5%uint63, 3%uint63); (5%uint63, 3%uint63); (20%uint63, 60%uint63); (20%uint63, 61%uint63); (20%uint63, 62%uint63); (20%uint63, 63%uint63); (36%uint63, 50%uint63); (5%uint63, 3%uint63); (37%uint63, 50%uint63); (5%uint63, 3%uint63); (38%uint63, 50%uint63); (5%uint63, 3%uint63); (39%uint63, 50%uint63); (5%uint63, 3%uint63); (20%uint63, 63%uint63); (5%uint63, 3%uint63); (40%uint63, 50%uint63); (41%uint63, 50%uint63); (42%uint63, 50%uint63); (42%uint63, 50%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 43%uint63); (18%uint63, 12%uint63); (18%uint63, 13%uint63); (18%uint63, 14%uint63); (18%uint63, 15%uint63); (8%uint63, 10%uint63); (8%uint63, 11%uint63); (49%uint63, 4%uint63); (50%uint63, 5%uint63); (20%uint63, 43%uint63); (21%uint63, 43%uint63); (30%uint63, 43%uint63); (31%uint63, 43%uint63); (51%uint63, 6%uint63); (52%uint63, 7%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (8%uint63, 24%uint63); (8%uint63, 25%uint63); (18%uint63, 32%uint63); (18%uint63, 33%uint63); (52%uint63, 22%uint63); (52%uint63, 23%uint63); (18%uint63, 34%uint63); (18%uint63, 34%uint63); (52%uint63, 26%uint63); (52%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (36%uint63, 43%uint63); (37%uint63, 43%uint63); (37%uint63, 43%uint63); (52%uint63, 27%uint63); (8%uint63, 35%uint63); (8%uint63, 35%uint63); (62%uint63, 43%uint63); (63%uint63, 43%uint63); (18%uint63, 38%uint63); (18%uint63, 39%uint63); (63%uint63, 43%uint63); (19%uint63, 44%uint63); (19%uint63, 55%uint63); (18%uint63, 42%uint63); (18%uint63, 42%uint63); (53%uint63, 40%uint63); (54%uint63, 41%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (8%uint63, 11%uint63); (19%uint63, 61%uint63); (57%uint63, 41%uint63); (8%uint63, 11%uint63); (59%uint63, 41%uint63); (8%uint63, 11%uint63); (59%uint63, 41%uint63); (19%uint63, 61%uint63); (8%uint63, 29%uint63); (8%uint63, 29%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (12%uint63, 38%uint63); (7%uint63, 11%uint63); (7%uint63, 13%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 16%uint63); (7%uint63, 18%uint63); (6%uint63, 8%uint63); (10%uint63, 14%uint63); (6%uint63, 9%uint63); (10%uint63, 15%uint63); (17%uint63, 38%uint63); (19%uint63, 38%uint63); (10%uint63, 24%uint63); (6%uint63, 20%uint63); (10%uint63, 27%uint63); (6%uint63, 21%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (25%uint63, 38%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (26%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (7%uint63, 31%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (36%uint63, 38%uint63); (52%uint63, 39%uint63); (53%uint63, 40%uint63); (53%uint63, 42%uint63); (7%uint63, 46%uint63); (53%uint63, 49%uint63); (7%uint63, 48%uint63); (7%uint63, 31%uint63); (6%uint63, 44%uint63); (10%uint63, 50%uint63); (6%uint63, 44%uint63); (10%uint63, 51%uint63); (53%uint63, 49%uint63); (45%uint63, 38%uint63); (47%uint63, 38%uint63); (6%uint63, 41%uint63); (6%uint63, 43%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (10%uint63, 15%uint63); (7%uint63, 48%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 5%uint63); (7%uint63, 11%uint63); (7%uint63, 13%uint63); (9%uint63, 40%uint63); (6%uint63, 3%uint63); (6%uint63, 4%uint63); (6%uint63, 10%uint63); (6%uint63, 12%uint63); (7%uint63, 14%uint63); (8%uint63, 16%uint63); (7%uint63, 15%uint63); (8%uint63, 17%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (24%uint63, 40%uint63); (25%uint63, 40%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 31%uint63); (7%uint63, 33%uint63); (26%uint63, 40%uint63); (27%uint63, 40%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (8%uint63, 30%uint63); (8%uint63, 32%uint63); (35%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (8%uint63, 34%uint63); (36%uint63, 40%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (7%uint63, 33%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (38%uint63, 41%uint63); (39%uint63, 45%uint63); (8%uint63, 62%uint63); (7%uint63, 33%uint63); (8%uint63, 63%uint63); (46%uint63, 61%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (7%uint63, 13%uint63); (8%uint63, 63%uint63); (8%uint63, 63%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 42%uint63); (7%uint63, 44%uint63); (7%uint63, 13%uint63); (47%uint63, 61%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (14%uint63, 3%uint63); (15%uint63, 38%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (14%uint63, 16%uint63); (14%uint63, 17%uint63); (11%uint63, 12%uint63); (11%uint63, 13%uint63); (10%uint63, 4%uint63); (10%uint63, 5%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (10%uint63, 8%uint63); (10%uint63, 9%uint63); (28%uint63, 38%uint63); (29%uint63, 38%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (30%uint63, 38%uint63); (31%uint63, 38%uint63); (14%uint63, 35%uint63); (14%uint63, 35%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (10%uint63, 26%uint63); (10%uint63, 27%uint63); (11%uint63, 25%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 32%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (10%uint63, 40%uint63); (10%uint63, 41%uint63); (62%uint63, 48%uint63); (14%uint63, 55%uint63); (14%uint63, 57%uint63); (43%uint63, 44%uint63); (62%uint63, 48%uint63); (11%uint63, 46%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (11%uint63, 46%uint63); (31%uint63, 38%uint63); (11%uint63, 46%uint63); (31%uint63, 38%uint63); (31%uint63, 38%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (10%uint63, 41%uint63); (11%uint63, 7%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 32%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (10%uint63, 38%uint63); (11%uint63, 38%uint63); (12%uint63, 38%uint63); (13%uint63, 38%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (5%uint63, 36%uint63); (35%uint63, 38%uint63); (5%uint63, 37%uint63); (5%uint63, 37%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (6%uint63, 31%uint63); (6%uint63, 31%uint63); (57%uint63, 39%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (60%uint63, 61%uint63); (4%uint63, 32%uint63); (4%uint63, 32%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (4%uint63, 53%uint63); (6%uint63, 23%uint63); (6%uint63, 23%uint63); (4%uint63, 54%uint63); (60%uint63, 63%uint63); (5%uint63, 59%uint63); (60%uint63, 63%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (7%uint63, 4%uint63); (7%uint63, 5%uint63); (6%uint63, 12%uint63); (6%uint63, 14%uint63); (7%uint63, 13%uint63); (10%uint63, 18%uint63); (7%uint63, 15%uint63); (10%uint63, 19%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (23%uint63, 38%uint63); (25%uint63, 38%uint63); (6%uint63, 22%uint63); (6%uint63, 24%uint63); (7%uint63, 26%uint63); (6%uint63, 28%uint63); (7%uint63, 27%uint63); (6%uint63, 30%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (7%uint63, 29%uint63); (10%uint63, 34%uint63); (7%uint63, 31%uint63); (10%uint63, 34%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (7%uint63, 31%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (57%uint63, 39%uint63); (58%uint63, 40%uint63); (58%uint63, 43%uint63); (6%uint63, 30%uint63); (6%uint63, 30%uint63); (58%uint63, 43%uint63); (41%uint63, 38%uint63); (42%uint63, 38%uint63); (10%uint63, 44%uint63); (10%uint63, 45%uint63); (7%uint63, 46%uint63); (7%uint63, 47%uint63); (42%uint63, 38%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (6%uint63, 48%uint63); (6%uint63, 49%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (58%uint63, 40%uint63); (58%uint63, 40%uint63)].
Local Definition dfa_21 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (6%uint63, 18%uint63); (6%uint63, 20%uint63); (11%uint63, 38%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (10%uint63, 24%uint63); (10%uint63, 25%uint63); (5%uint63, 19%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (10%uint63, 26%uint63); (6%uint63, 28%uint63); (10%uint63, 27%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (14%uint63, 38%uint63); (15%uint63, 38%uint63); (16%uint63, 38%uint63); (17%uint63, 38%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (5%uint63, 33%uint63); (6%uint63, 31%uint63); (5%uint63, 33%uint63); (32%uint63, 38%uint63); (34%uint63, 38%uint63); (34%uint63, 38%uint63); (53%uint63, 41%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 42%uint63); (54%uint63, 48%uint63); (5%uint63, 52%uint63); (5%uint63, 52%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (6%uint63, 20%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (54%uint63, 48%uint63); (6%uint63, 31%uint63); (5%uint63, 39%uint63); (5%uint63, 40%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (10%uint63, 25%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (6%uint63, 57%uint63)].
Local Definition dfa_22 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (18%uint63, 59%uint63); (19%uint63, 60%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (20%uint63, 61%uint63); (21%uint63, 63%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (5%uint63, 34%uint63); (35%uint63, 63%uint63); (36%uint63, 63%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 33%uint63); (36%uint63, 63%uint63); (8%uint63, 33%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 34%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (43%uint63, 44%uint63); (48%uint63, 63%uint63); (49%uint63, 63%uint63); (49%uint63, 63%uint63); (4%uint63, 58%uint63); (4%uint63, 58%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (5%uint63, 34%uint63); (42%uint63, 53%uint63); (42%uint63, 54%uint63); (42%uint63, 55%uint63); (8%uint63, 45%uint63); (42%uint63, 56%uint63)].
Local Definition dfa_23 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (8%uint63, 14%uint63); (8%uint63, 15%uint63); (18%uint63, 38%uint63); (19%uint63, 38%uint63); (8%uint63, 20%uint63); (8%uint63, 21%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (22%uint63, 38%uint63); (23%uint63, 38%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 35%uint63); (5%uint63, 36%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (8%uint63, 32%uint63); (8%uint63, 34%uint63); (28%uint63, 38%uint63); (5%uint63, 36%uint63); (29%uint63, 38%uint63); (8%uint63, 37%uint63); (8%uint63, 37%uint63); (29%uint63, 38%uint63); (41%uint63, 39%uint63); (43%uint63, 40%uint63); (43%uint63, 49%uint63); (4%uint63, 42%uint63); (5%uint63, 46%uint63); (4%uint63, 44%uint63); (5%uint63, 48%uint63); (56%uint63, 38%uint63); (8%uint63, 45%uint63); (58%uint63, 38%uint63); (8%uint63, 47%uint63); (43%uint63, 49%uint63); (58%uint63, 38%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (51%uint63, 40%uint63); (4%uint63, 60%uint63); (52%uint63, 40%uint63); (4%uint63, 60%uint63); (53%uint63, 40%uint63); (5%uint63, 36%uint63); (54%uint63, 40%uint63); (54%uint63, 40%uint63); (5%uint63, 48%uint63)].
Local Definition dfa_24 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (7%uint63, 8%uint63); (5%uint63, 4%uint63); (7%uint63, 9%uint63); (5%uint63, 6%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (7%uint63, 14%uint63); (7%uint63, 15%uint63); (10%uint63, 18%uint63); (10%uint63, 19%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (5%uint63, 22%uint63); (5%uint63, 24%uint63); (7%uint63, 23%uint63); (10%uint63, 32%uint63); (7%uint63, 25%uint63); (10%uint63, 33%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (10%uint63, 34%uint63); (10%uint63, 34%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (7%uint63, 29%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (7%uint63, 47%uint63); (7%uint63, 48%uint63); (5%uint63, 40%uint63); (5%uint63, 41%uint63); (43%uint63, 55%uint63); (50%uint63, 38%uint63); (51%uint63, 38%uint63); (10%uint63, 45%uint63); (10%uint63, 46%uint63); (51%uint63, 38%uint63); (5%uint63, 31%uint63); (5%uint63, 31%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (7%uint63, 48%uint63); (43%uint63, 55%uint63); (7%uint63, 62%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63)].
Local Definition dfa_25 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (12%uint63, 3%uint63); (7%uint63, 11%uint63); (13%uint63, 6%uint63); (15%uint63, 18%uint63); (16%uint63, 20%uint63); (13%uint63, 10%uint63); (25%uint63, 41%uint63); (26%uint63, 49%uint63); (19%uint63, 24%uint63); (15%uint63, 18%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (33%uint63, 49%uint63); (17%uint63, 6%uint63); (13%uint63, 22%uint63); (12%uint63, 14%uint63); (21%uint63, 34%uint63); (13%uint63, 28%uint63); (15%uint63, 18%uint63); (29%uint63, 6%uint63); (56%uint63, 24%uint63); (47%uint63, 49%uint63); (15%uint63, 18%uint63); (13%uint63, 27%uint63); (13%uint63, 30%uint63); (39%uint63, 35%uint63); (56%uint63, 24%uint63); (12%uint63, 23%uint63); (44%uint63, 36%uint63); (45%uint63, 37%uint63); (46%uint63, 38%uint63); (13%uint63, 31%uint63); (48%uint63, 50%uint63); (15%uint63, 18%uint63); (15%uint63, 18%uint63); (15%uint63, 18%uint63); (15%uint63, 18%uint63); (13%uint63, 28%uint63); (47%uint63, 49%uint63); (15%uint63, 18%uint63); (46%uint63, 38%uint63); (46%uint63, 38%uint63); (13%uint63, 28%uint63); (13%uint63, 28%uint63); (13%uint63, 28%uint63); (13%uint63, 32%uint63); (29%uint63, 6%uint63); (15%uint63, 18%uint63); (62%uint63, 50%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (33%uint63, 49%uint63); (33%uint63, 49%uint63); (13%uint63, 28%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (26%uint63, 49%uint63); (33%uint63, 49%uint63); (29%uint63, 6%uint63); (29%uint63, 6%uint63); (29%uint63, 6%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_076_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0LF1LB_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0RF1RB_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0RA1LB_0LF1RE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0LA1RB_0RF1LE_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0RA1LB_0RA1RE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0LA1RB_0LA1LE_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0RA1LB_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0LA1RB_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LB_1RF0RE_0LE1LA_0RA0LD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RB_1LF0LE_0RE1RA_0LA0RD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LB_1RF0RE_0LE1LA_0RA0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RB_1LF0LE_0RE1RA_0LA0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LB_1RF0RE_0LE1LA_0RA1LE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RB_1LF0LE_0RE1RA_0LA1RE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LB_1RF0RE_0LE1LA_0RA1RB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RB_1LF0LE_0RE1RA_0LA1LB_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LD_1LB1RE_0RF0LE_0RA0LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RD_1RB1LE_0LF0RE_0LA0RC_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LD_1LB1RE_0RF0LE_0RA1RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RD_1RB1LE_0LF0RE_0LA1LE_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE0LC_1RF0RE_0RA1RA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LE0RC_1LF0LE_0LA1LA_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LB_1RE0LC_0RF1RD_1RA1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RB_1LE0RC_0LF1LD_1LA1RD_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1LA0LC_1RF---_0RA0LB_1RC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RF0RD_1RA0RC_1LF---_0LA0RB_1LC1RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RE0RA_1LB1RF_---0LA_0RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1LE0LA_1RB1LF_---0RA_0LA1RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RE0RF_1LB1RF_---0RA_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1LE0LF_1RB1LF_---0LA_0LA1RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RE1RG_1LB1RF_---0RA_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1LE1LG_1RB1LF_---0LA_0LA1RF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_1RA0LF_1RF0RC_1LB0LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA0RD_1LA0RF_1LF0LC_1RB0RF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_1RE0LF_1RC1LD_1LC0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA0RD_1LE0RF_1LC1RD_1RC0RB_1LC---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LB_1LE0RA_1RD0LC_0RC1LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RB_1RE0LA_1LD0RC_0LC1RE_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LE0LB_1RA0LA_0RC0RE_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0RD_0RE0RB_1LA0RA_0LC0LE_1RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0RD_1RF0RB_0LD0LC_0RG---_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0LD_1LF0LB_0RD0RC_0LG---_1LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_1LB0LD_1RA0LC_---1RG_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_1RB0RD_1LA0RC_---1LG_0LG1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LB_1LB0LE_0RA1RE_0LD1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RB_1RB0RE_0LA1LE_0RD1LA_0LD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD1LB_0RA1LE_0LE1LA_1RD0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD1RB_0LA1RE_0RE1RA_1LD0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF0LD_1LE0RA_1RE0LB_1RD1RF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF0RD_1RE0LA_1LE0RB_1LD1LF_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_25 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD1LB_1RE0LC_0RF1LA_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD1RB_1LE0RC_0LF1RA_0RB1LG_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_26 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_0LB0RD_1RA0RF_1RE0RC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_0RB0LD_1LA0LF_1LE0LC_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_27 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_0LB0RD_1RF0LE_1RA0RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_0RB0LD_1LF0RE_1LA0LE_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_28 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_0LB1LC_1RA0RF_1RE0RC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_0RB1RC_1LA0LF_1LE0LC_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_29 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LF0RD_0RA0RE_1RC0LF_1RA1LB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1RF0LD_0LA0LE_1LC0RF_1LA1RB_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_30 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RB0LD_0LB0RD_1RF0LE_1RA0RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LB0RD_0RB0LD_1LF0RE_1LA0LE_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_31 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RB1LD_0LE0LC_0RF0RA_0LB---_1RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LB1RD_0RE0RC_0LF0LA_0RB---_1LE1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_32 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0RC_1RE0RG_1LB0LF_1RE0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0LC_1LE0LG_1RB0RF_1LE0RE_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_33 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD1LB_0RA1RD_0LC0RF_0RE1RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD1RB_0LA1LD_0RC0LF_0LE1LE_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_34 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD1LB_0RA1RD_0LC0RF_0RE1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD1RB_0LA1LD_0RC0LF_0LE1LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_35 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD1LB_0RA1RD_0LC0RF_1RD1RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD1RB_0LA1LD_0RC0LF_1LD1LE_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_36 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD1LB_0RA1RD_0LC0RF_1RD1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD1RB_0LA1LD_0RC0LF_1LD1LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_37 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RD0LB_1RA0RE_1RD0LD_0LE0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LD0RB_1LA0LE_1LD0RD_0RE0RC_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_38 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_0RA0RE_1RF1LD_0RC1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD0RB_0LA0LE_1LF1RD_0LC1LE_0LE---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_39 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_1RF1RE_0RD---_0RA0RG_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD0RB_1LF1LE_0LD---_0LA0LG_0RC1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_40 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_1RF1RE_0RD---_0RA0RG_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD0RB_1LF1LE_0LD---_0LA0LG_0RC1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_41 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RE0RD_---1LB_1RA1LF_1RC0LF_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LE0LD_---1RB_1LA1RF_1LC0RF_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_076_42 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LB_---0RE_1RF0RC_1LB1RF_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD0RB_---0LE_1LF0LC_1RB1LF_0RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_43 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LB_---0RE_1RF1RC_1LB1RF_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD0RB_---0LE_1LF1LC_1RB1LF_0RF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_44 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LB_1RF1RE_0RD---_0RA1RD_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD0RB_1LF1LE_0LD---_0LA1LD_0LC0LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_45 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RF0RD_1RC1LE_0LD0LC_0LE1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LF0LD_1LC1RE_0RD0RC_0RE1LA_0LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_46 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0RD_1LF0LB_0RF0RE_1LD1LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0LD_1RF0RB_0LF0LE_1RD1RC_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_47 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1LD_0LE1LE_0RB0LC_1RA0RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1RD_0RE1RE_0LB0RC_1LA0LF_---1LE") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_48 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RE0LD_0LC0LB_0RF1RE_1RB1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LE_0LE0RD_0RC0RB_0LF1LE_1LB1LA_0LD---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_49 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_0LE0LF_1RA0RF_1LB0RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_0RE0RF_1LA0LF_1RB0LF_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_50 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA1LD_1LA1LC_---0RF_0RB0RC_1RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA1RD_1RA1RC_---0LF_0LB0LC_1LC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_51 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1LD_1LE0RD_1RF0LG_0RC0RA_1LE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_---1RD_1RE0LD_1LF0RG_0LC0LA_1RE1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_52 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LB_1LE0RG_0LF0LC_0RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD0RB_1RE0LG_0RF0RC_0LA0LG_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_53 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LB_1LE0RG_0LF0LC_0RA1RC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD0RB_1RE0LG_0RF0RC_0LA1LC_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_54 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LB_1LE1RE_0LF0LC_0RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD0RB_1RE1LE_0RF0RC_0LA0LG_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_55 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_1RF0RB_0LD0LC_0RG---_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0LD_1LF0LB_0RD0RC_0LG---_1LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_56 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_1RE0RE_0LB0RD_1LG0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RA0RD_1LE0LE_0RB0LD_1RG0LA_---0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_076_57 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LD_1LE1LC_1LA0RE_---1RE_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RD_1RE1RC_1RA0LE_---1LE_1RD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_58 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RF_0RA1LE_1LF0LC_1LD0RA_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC---_0RD1LF_0LA1RE_1RF0RC_1RD0LA_0LE1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_59 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RD_---1LE_0RG1LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LD_---1RE_0LG1RF_1RB0RA_0LA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_60 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LB1LD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RB1RD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_61 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LB1RD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RB1LD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_62 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LC1LD_0LF0LE_0RA0RF_1RE1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RC1RD_0RF0RE_0LA0LF_1LE1RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_63 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_0LA1LE_0LC0RF_0LB0LF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LA_0RA1RE_0RC0LF_0RB0RF_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_64 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0LE0LE_1RB0LB_1RA0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0RE0RE_1LB0RB_1LA0RG_0LB---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_65 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0LE0LE_1RB0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0RE0RE_1LB0RB_1LA1LC_0LB---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_66 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0RD0LE_1RB0LB_1RA0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0LD0RE_1LB0RB_1LA0RG_0LB---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_67 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0RD0LE_1RB0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0LD0RE_1LB0RB_1LA1LC_0LB---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_68 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0RE0LE_1RB0LB_1RA0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0LE0RE_1LB0RB_1LA0RG_0LB---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_69 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_0RE0LE_1RB0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_0LE0RE_1LB0RB_1LA1LC_0LB---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_70 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RC0LE_1RB0LB_1RA0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LC0RE_1LB0RB_1LA0RG_0LB---") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_71 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RC0LE_1RB0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LC0RE_1LB0RB_1LA1LC_0LB---") dfa_22 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_72 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RC0LE_1RD0LB_1RA0LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LC0RE_1LD0RB_1LA0RG_0LB---") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_73 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RC0LE_1RD0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LC0RE_1LD0RB_1LA1LC_0LB---") dfa_22 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_74 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RF0LE_0RC0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LF0RE_0LC0RB_1LA1LC_0LB---") dfa_23 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_75 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RF_1RF0LE_1RB0LB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LF_1LF0RE_1LB0RB_1LA1LC_0LB---") dfa_24 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_76 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1RE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_77 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LF_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1RF_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_78 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LF_1RF1LE_0LD0LF_1RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1RF_1LF1RE_0RD0RF_1LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_79 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1LE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_80 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RF_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1LF_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_076_81 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD0RF_0LE---_1LB1LE_1RG0RA_0RB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD0LF_0RE---_1RB1RE_1LG0LA_0LB1LB") dfa_25 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_82 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RA1LE_1LF0LG_1LD0RG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_0RB---_1LA1RE_1RF0RG_1RD0LG_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_83 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_1LF0LG_1LD0RG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_0RB---_1LF1RE_1RF0RG_1RD0LG_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_84 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RB_1LE0RF_1LB0LE_1RC0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LB_1RE0LF_1RB0RE_1LC0LA_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_85 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0LA_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0RA_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_86 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0LD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0RD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_87 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RB_1RA1LE_1RF0LA_1RA0RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LB_1LA1RE_1LF0RA_1LA0LE_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_88 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_89 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_0RC1LE_0LF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_0LC1RE_0RF1LA_1RC0RC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_90 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LE1LE_0LF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RE1RE_0RF1LA_1RC0RC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_91 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1RB1LE_0LF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1LB1RE_0RF1LA_1RC0RC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_92 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_93 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_94 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LB_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RB_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_95 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LB_1RF1LE_0RC0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RB_1LF1RE_0LC0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_96 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LB_1RF1LE_1RC0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RB_1LF1RE_1LC0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_97 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_98 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_076_99 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
