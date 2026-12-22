(* FAR7_016.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 16/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 21%uint63); (30%uint63, 3%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (31%uint63, 4%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (34%uint63, 7%uint63); (35%uint63, 8%uint63); (36%uint63, 9%uint63); (37%uint63, 11%uint63); (38%uint63, 12%uint63); (38%uint63, 12%uint63); (39%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (40%uint63, 49%uint63); (30%uint63, 3%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (37%uint63, 63%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (37%uint63, 63%uint63); (19%uint63, 28%uint63); (19%uint63, 28%uint63); (14%uint63, 23%uint63); (30%uint63, 3%uint63); (40%uint63, 49%uint63); (30%uint63, 3%uint63); (40%uint63, 49%uint63); (40%uint63, 49%uint63); (40%uint63, 49%uint63); (40%uint63, 49%uint63); (30%uint63, 3%uint63); (40%uint63, 49%uint63); (40%uint63, 49%uint63); (30%uint63, 3%uint63); (41%uint63, 25%uint63); (30%uint63, 3%uint63); (20%uint63, 29%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 8%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (2%uint63, 7%uint63); (38%uint63, 23%uint63); (6%uint63, 41%uint63); (40%uint63, 23%uint63); (42%uint63, 23%uint63); (43%uint63, 23%uint63); (2%uint63, 9%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (58%uint63, 28%uint63); (60%uint63, 29%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (48%uint63, 23%uint63); (49%uint63, 23%uint63); (49%uint63, 23%uint63); (44%uint63, 46%uint63); (45%uint63, 47%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 21%uint63); (50%uint63, 52%uint63); (51%uint63, 53%uint63); (55%uint63, 54%uint63); (62%uint63, 30%uint63); (57%uint63, 56%uint63); (63%uint63, 32%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (2%uint63, 31%uint63); (63%uint63, 35%uint63); (2%uint63, 33%uint63); (12%uint63, 41%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (17%uint63, 41%uint63); (18%uint63, 41%uint63); (2%uint63, 39%uint63); (2%uint63, 39%uint63); (2%uint63, 7%uint63); (2%uint63, 7%uint63); (24%uint63, 41%uint63); (25%uint63, 41%uint63); (26%uint63, 41%uint63); (2%uint63, 7%uint63); (27%uint63, 41%uint63); (2%uint63, 7%uint63); (2%uint63, 16%uint63); (2%uint63, 7%uint63); (2%uint63, 16%uint63); (27%uint63, 41%uint63); (2%uint63, 16%uint63); (2%uint63, 16%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 10%uint63); (9%uint63, 6%uint63); (5%uint63, 23%uint63); (18%uint63, 11%uint63); (8%uint63, 36%uint63); (7%uint63, 14%uint63); (41%uint63, 19%uint63); (7%uint63, 15%uint63); (12%uint63, 21%uint63); (13%uint63, 44%uint63); (26%uint63, 22%uint63); (47%uint63, 20%uint63); (16%uint63, 23%uint63); (17%uint63, 23%uint63); (49%uint63, 33%uint63); (54%uint63, 35%uint63); (7%uint63, 34%uint63); (28%uint63, 44%uint63); (32%uint63, 44%uint63); (24%uint63, 42%uint63); (46%uint63, 36%uint63); (25%uint63, 21%uint63); (43%uint63, 56%uint63); (26%uint63, 52%uint63); (7%uint63, 31%uint63); (54%uint63, 57%uint63); (47%uint63, 20%uint63); (47%uint63, 37%uint63); (47%uint63, 38%uint63); (40%uint63, 23%uint63); (47%uint63, 20%uint63); (29%uint63, 44%uint63); (27%uint63, 23%uint63); (30%uint63, 44%uint63); (39%uint63, 21%uint63); (50%uint63, 44%uint63); (51%uint63, 44%uint63); (26%uint63, 52%uint63); (54%uint63, 35%uint63); (7%uint63, 59%uint63); (58%uint63, 42%uint63); (7%uint63, 55%uint63); (45%uint63, 21%uint63); (26%uint63, 52%uint63); (41%uint63, 19%uint63); (7%uint63, 59%uint63); (47%uint63, 60%uint63); (7%uint63, 34%uint63); (47%uint63, 20%uint63); (47%uint63, 20%uint63); (46%uint63, 36%uint63); (54%uint63, 57%uint63); (7%uint63, 34%uint63); (63%uint63, 23%uint63); (46%uint63, 36%uint63); (48%uint63, 44%uint63); (43%uint63, 56%uint63); (53%uint63, 23%uint63); (51%uint63, 44%uint63); (43%uint63, 56%uint63); (54%uint63, 57%uint63); (54%uint63, 35%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 44%uint63); (23%uint63, 6%uint63); (5%uint63, 45%uint63); (25%uint63, 7%uint63); (8%uint63, 46%uint63); (9%uint63, 53%uint63); (28%uint63, 10%uint63); (38%uint63, 11%uint63); (12%uint63, 53%uint63); (13%uint63, 53%uint63); (38%uint63, 14%uint63); (38%uint63, 15%uint63); (16%uint63, 53%uint63); (17%uint63, 53%uint63); (38%uint63, 18%uint63); (38%uint63, 19%uint63); (20%uint63, 53%uint63); (20%uint63, 53%uint63); (38%uint63, 19%uint63); (22%uint63, 33%uint63); (26%uint63, 52%uint63); (32%uint63, 33%uint63); (49%uint63, 29%uint63); (35%uint63, 33%uint63); (48%uint63, 52%uint63); (25%uint63, 31%uint63); (42%uint63, 33%uint63); (41%uint63, 53%uint63); (54%uint63, 37%uint63); (24%uint63, 53%uint63); (36%uint63, 52%uint63); (27%uint63, 45%uint63); (25%uint63, 39%uint63); (43%uint63, 52%uint63); (58%uint63, 52%uint63); (59%uint63, 53%uint63); (57%uint63, 33%uint63); (30%uint63, 53%uint63); (54%uint63, 51%uint63); (38%uint63, 62%uint63); (55%uint63, 52%uint63); (61%uint63, 52%uint63); (3%uint63, 44%uint63); (3%uint63, 44%uint63); (3%uint63, 44%uint63); (25%uint63, 50%uint63); (48%uint63, 52%uint63); (57%uint63, 33%uint63); (40%uint63, 53%uint63); (59%uint63, 53%uint63); (34%uint63, 45%uint63); (3%uint63, 44%uint63); (57%uint63, 33%uint63); (61%uint63, 52%uint63); (54%uint63, 51%uint63); (63%uint63, 52%uint63); (48%uint63, 52%uint63); (38%uint63, 62%uint63); (25%uint63, 50%uint63); (48%uint63, 52%uint63); (17%uint63, 53%uint63); (61%uint63, 52%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 45%uint63); (23%uint63, 6%uint63); (5%uint63, 46%uint63); (24%uint63, 7%uint63); (8%uint63, 47%uint63); (9%uint63, 53%uint63); (27%uint63, 10%uint63); (31%uint63, 11%uint63); (12%uint63, 53%uint63); (13%uint63, 53%uint63); (31%uint63, 14%uint63); (31%uint63, 15%uint63); (16%uint63, 53%uint63); (17%uint63, 53%uint63); (31%uint63, 18%uint63); (31%uint63, 19%uint63); (20%uint63, 53%uint63); (20%uint63, 53%uint63); (31%uint63, 19%uint63); (22%uint63, 32%uint63); (26%uint63, 48%uint63); (33%uint63, 32%uint63); (38%uint63, 32%uint63); (39%uint63, 34%uint63); (54%uint63, 48%uint63); (43%uint63, 32%uint63); (24%uint63, 29%uint63); (25%uint63, 53%uint63); (41%uint63, 44%uint63); (60%uint63, 32%uint63); (28%uint63, 46%uint63); (35%uint63, 48%uint63); (58%uint63, 53%uint63); (54%uint63, 48%uint63); (24%uint63, 37%uint63); (30%uint63, 53%uint63); (42%uint63, 48%uint63); (60%uint63, 32%uint63); (49%uint63, 44%uint63); (60%uint63, 32%uint63); (54%uint63, 48%uint63); (50%uint63, 48%uint63); (58%uint63, 53%uint63); (56%uint63, 45%uint63); (57%uint63, 45%uint63); (59%uint63, 45%uint63); (36%uint63, 46%uint63); (60%uint63, 32%uint63); (54%uint63, 48%uint63); (24%uint63, 52%uint63); (40%uint63, 53%uint63); (61%uint63, 45%uint63); (54%uint63, 48%uint63); (49%uint63, 44%uint63); (23%uint63, 6%uint63); (23%uint63, 6%uint63); (31%uint63, 15%uint63); (23%uint63, 6%uint63); (62%uint63, 48%uint63); (23%uint63, 6%uint63); (54%uint63, 48%uint63); (27%uint63, 10%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 3%uint63); (4%uint63, 34%uint63); (5%uint63, 35%uint63); (23%uint63, 6%uint63); (26%uint63, 7%uint63); (8%uint63, 36%uint63); (9%uint63, 38%uint63); (29%uint63, 10%uint63); (43%uint63, 11%uint63); (12%uint63, 46%uint63); (13%uint63, 60%uint63); (43%uint63, 14%uint63); (43%uint63, 15%uint63); (16%uint63, 60%uint63); (17%uint63, 60%uint63); (43%uint63, 18%uint63); (43%uint63, 19%uint63); (20%uint63, 60%uint63); (20%uint63, 60%uint63); (43%uint63, 19%uint63); (22%uint63, 33%uint63); (25%uint63, 50%uint63); (32%uint63, 33%uint63); (51%uint63, 28%uint63); (49%uint63, 50%uint63); (41%uint63, 33%uint63); (26%uint63, 30%uint63); (53%uint63, 60%uint63); (45%uint63, 33%uint63); (24%uint63, 38%uint63); (55%uint63, 40%uint63); (42%uint63, 50%uint63); (27%uint63, 35%uint63); (4%uint63, 34%uint63); (4%uint63, 34%uint63); (4%uint63, 34%uint63); (26%uint63, 39%uint63); (4%uint63, 34%uint63); (31%uint63, 38%uint63); (53%uint63, 60%uint63); (48%uint63, 50%uint63); (59%uint63, 50%uint63); (58%uint63, 33%uint63); (55%uint63, 54%uint63); (56%uint63, 50%uint63); (4%uint63, 34%uint63); (26%uint63, 52%uint63); (62%uint63, 50%uint63); (49%uint63, 50%uint63); (37%uint63, 35%uint63); (58%uint63, 33%uint63); (44%uint63, 38%uint63); (43%uint63, 63%uint63); (53%uint63, 60%uint63); (58%uint63, 33%uint63); (62%uint63, 50%uint63); (55%uint63, 54%uint63); (56%uint63, 50%uint63); (49%uint63, 50%uint63); (4%uint63, 34%uint63); (26%uint63, 52%uint63); (49%uint63, 50%uint63); (17%uint63, 60%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 21%uint63); (30%uint63, 3%uint63); (11%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (31%uint63, 4%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (32%uint63, 5%uint63); (20%uint63, 29%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 8%uint63); (35%uint63, 9%uint63); (36%uint63, 10%uint63); (37%uint63, 12%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (39%uint63, 21%uint63); (49%uint63, 21%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (47%uint63, 52%uint63); (35%uint63, 9%uint63); (37%uint63, 12%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (40%uint63, 25%uint63); (37%uint63, 12%uint63); (30%uint63, 3%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (58%uint63, 23%uint63); (47%uint63, 52%uint63); (17%uint63, 26%uint63); (19%uint63, 28%uint63); (17%uint63, 26%uint63); (19%uint63, 28%uint63); (33%uint63, 45%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (47%uint63, 52%uint63); (17%uint63, 26%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (23%uint63, 4%uint63); (3%uint63, 9%uint63); (24%uint63, 5%uint63); (15%uint63, 10%uint63); (16%uint63, 11%uint63); (24%uint63, 12%uint63); (24%uint63, 13%uint63); (24%uint63, 14%uint63); (6%uint63, 9%uint63); (7%uint63, 9%uint63); (8%uint63, 9%uint63); (17%uint63, 20%uint63); (18%uint63, 21%uint63); (19%uint63, 22%uint63); (41%uint63, 38%uint63); (47%uint63, 40%uint63); (52%uint63, 50%uint63); (54%uint63, 53%uint63); (56%uint63, 55%uint63); (25%uint63, 9%uint63); (26%uint63, 9%uint63); (27%uint63, 9%uint63); (23%uint63, 4%uint63); (23%uint63, 4%uint63); (24%uint63, 57%uint63); (24%uint63, 59%uint63); (24%uint63, 63%uint63); (24%uint63, 33%uint63); (24%uint63, 34%uint63); (24%uint63, 35%uint63); (24%uint63, 36%uint63); (24%uint63, 36%uint63); (58%uint63, 37%uint63); (61%uint63, 39%uint63); (61%uint63, 46%uint63); (61%uint63, 46%uint63); (43%uint63, 9%uint63); (16%uint63, 44%uint63); (48%uint63, 9%uint63); (16%uint63, 51%uint63); (23%uint63, 4%uint63); (56%uint63, 55%uint63); (24%uint63, 63%uint63); (28%uint63, 9%uint63); (56%uint63, 55%uint63); (48%uint63, 9%uint63); (23%uint63, 4%uint63); (24%uint63, 63%uint63); (56%uint63, 55%uint63); (16%uint63, 60%uint63); (29%uint63, 9%uint63); (23%uint63, 4%uint63); (16%uint63, 62%uint63); (23%uint63, 4%uint63); (16%uint63, 62%uint63); (23%uint63, 4%uint63); (42%uint63, 22%uint63); (56%uint63, 55%uint63); (45%uint63, 22%uint63); (30%uint63, 9%uint63); (56%uint63, 55%uint63); (31%uint63, 9%uint63); (49%uint63, 22%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (47%uint63, 22%uint63); (49%uint63, 23%uint63); (51%uint63, 24%uint63); (53%uint63, 25%uint63); (55%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 45%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 39%uint63); (19%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 30%uint63); (2%uint63, 41%uint63); (2%uint63, 31%uint63); (2%uint63, 42%uint63); (2%uint63, 32%uint63); (2%uint63, 43%uint63); (2%uint63, 33%uint63); (2%uint63, 43%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (37%uint63, 21%uint63); (2%uint63, 59%uint63); (38%uint63, 21%uint63); (2%uint63, 61%uint63); (38%uint63, 21%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (51%uint63, 26%uint63); (52%uint63, 27%uint63); (54%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 58%uint63); (62%uint63, 21%uint63); (2%uint63, 58%uint63); (62%uint63, 21%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 37%uint63); (2%uint63, 30%uint63); (2%uint63, 38%uint63); (2%uint63, 31%uint63); (2%uint63, 39%uint63); (2%uint63, 32%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 34%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (19%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 59%uint63); (35%uint63, 21%uint63); (2%uint63, 61%uint63); (35%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (56%uint63, 22%uint63); (58%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 32%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 37%uint63); (2%uint63, 44%uint63); (2%uint63, 38%uint63); (2%uint63, 44%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 10%uint63); (6%uint63, 22%uint63); (7%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (37%uint63, 24%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (44%uint63, 31%uint63); (45%uint63, 32%uint63); (46%uint63, 33%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (47%uint63, 34%uint63); (47%uint63, 34%uint63); (4%uint63, 17%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (40%uint63, 57%uint63); (41%uint63, 58%uint63); (42%uint63, 59%uint63); (43%uint63, 60%uint63); (14%uint63, 23%uint63); (15%uint63, 23%uint63); (16%uint63, 23%uint63); (19%uint63, 23%uint63); (20%uint63, 23%uint63); (48%uint63, 61%uint63); (49%uint63, 62%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (21%uint63, 23%uint63); (21%uint63, 23%uint63); (4%uint63, 51%uint63); (4%uint63, 52%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_016_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RF_0RF0RC_1RG1RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LF_0LF0LC_1LG1LE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_0LB1LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_0RB1RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_0LB1LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_0RB1RD_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_0LB1RE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_0RB1LE_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_0LC1LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_0RC1RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_0LC1RE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_0RC1LE_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1LB1LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1RB1RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1LB1RE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1RB1LE_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1RD1LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1LD1RD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1RD1LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1LD1RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1RD1RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1LD1LE_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RG_0RF0RC_1RD1RE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0LB0LG_0LF0LC_1LD1LE_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LA0LC_1RF1RC_---1RG_1LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RA0RC_1LF1LC_---1LG_1RB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LA0LC_1RF1RD_---1RG_1LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RA0RC_1LF1LD_---1LG_1RE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LA0LD_0RF1RF_1RA1LG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RA0RD_0LF1LF_1LA1RG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_15 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LA0LD_0RF1RG_1RA1LB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RA0RD_0LF1LG_1LA1RB_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_16 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RC_0LE1LA_1LF0LA_1RG0RF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LC_0RE1RA_1RF0RA_1LG0LF_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_17 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LA0LA_0RG0RA_0RA---_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RA0RA_0LG0LA_0LA---_0RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_18 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LA0LA_0RG0RA_0RA---_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RA0RA_0LG0LA_0LA---_1LB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_19 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LA0LD_0RA0RG_1RC1LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RA0RD_0LA0LG_1LC1RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LA0LD_0RA0RG_1RC1LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RA0RD_0LA0LG_1LC1RF_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA0LD_0RE0RF_1RC---_1RB0RG_0LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA0RD_0LE0LF_1LC---_1LB0LG_0RG0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0LE0LD_1LC0RA_0RG0RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1RD_0RE0RD_1RC0LA_0LG0LA_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_23 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0LE0LD_1LC0RA_0RG1RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1RD_0RE0RD_1RC0LA_0LG1LD_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RG1RE_1RF0LB_1LA1RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LG1LE_1LF0RB_1RA1LA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_25 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1RC0LE_1LA0LE_0RA---_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_1LC0RE_1RA0RE_0LA---_0RG0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_26 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0RF_1RE1LD_1RA0LE_1LC0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD0LF_1LE1RD_1LA0RE_1RC0LD_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_27 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_0LE0RC_0LF1LD_1RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RA0RD_0RE0LC_0RF1RD_1LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_28 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_1LE0RB_1RF1LC_---1RB_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RA0RD_1RE0LB_1LF1RC_---1LB_1LF1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_29 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_1RE0RA_0LE0RF_1RC---_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RA0RD_1LE0LA_0RE0LF_1LC---_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_30 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_1RE0RG_0LE0RF_1RC---_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RA0RD_1LE0LG_0RE0LF_1LC---_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_31 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RD_1RA0LE_0RF1LF_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LD_1LA0RE_0LF1RF_0RC0RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_32 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RD_1RA0LE_1LD1LF_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LD_1LA0RE_1RD1RF_0RC0RD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_33 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RD_1RC1RE_0RC1LF_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LD_1LC1LE_0LC1RF_1RA0RF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_34 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD0RE_1LA1LE_1LA0RF_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD0LE_1RA1RE_1RA0LF_1LG1LC_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_35 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD1RE_0LC0LG_0RF---_1LF1RA_1LD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD1LE_0RC0RG_0LF---_1RF1LA_1RD1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_36 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_0LE1RD_1LF0RA_1LG0LF_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RB1LC_0LD---_0RE1LD_1RF0LA_1RG0RF_0RA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_37 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1LC_1LE0RE_1RF0LG_0RC0RA_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC---_1LD1RC_1RE0LE_1LF0RG_0LC0LA_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_38 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA0RD_0RE1RF_1LF0RC_0LG---_1LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LB_1LA0LD_0LE1LF_1RF0LC_0RG---_1RA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_39 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RD1LB_1LE0RF_0LE1LC_1RG0RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LB_1LD1RB_1RE0LF_0RE1RC_1LG0LA_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_40 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RE1LD_1RB0LB_1LA0RF_1RB0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LC_1LE1RD_1LB0RB_1RA0LF_1LB0LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_41 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RF0RD_1LE1RG_1LB0LB_0RA---_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LF0LD_1RE1LG_1RB0RB_0LA---_1LC0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_42 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LB0LA_0RF0RC_1RC0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA0RD_1RB0RA_0LF0LC_1LC0LG_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_43 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LB0LA_0RF0RC_1RC1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA0RD_1RB0RA_0LF0LC_1LC1LG_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_44 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RA1RD_1LE0LB_1LA0LE_0RB1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LF_1LA1LD_1RE0RB_1RA0RE_0LB1LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_45 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LD1LD_1RD0LE_1LF1RA_1RB0LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RD1RD_1LD0RE_1RF1LA_1LB0RB_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_46 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LF0RD_1RE1LB_1RC0RA_1LD1RF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RF0LD_1LE1RB_1LC0LA_1RD1LF_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_47 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RE1LD_1LB0RA_1LF---_1LA1RF_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC0LG_0LE1RD_1RB0LA_1RF---_1RA1LF_1LC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_48 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_1LA0RE_0RF1RE_---0RG_0LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1RB_1LC1LD_1RA0LE_0LF1LE_---0LG_0RA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_49 : ~halts (TM_from_str "1RB0LD_0LC1LC_1RA1LD_1RE1LA_0RF0RC_---0RG_1LD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1RC_1LA1RD_1LE1RA_0LF0LC_---0LG_1RD1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_50 : ~halts (TM_from_str "1RB0LD_0LC1LC_1RA1LD_1RE1LA_0RF0RC_---0RG_1RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1RC_1LA1RD_1LE1RA_0LF0LC_---0LG_1LB1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_51 : ~halts (TM_from_str "1RB0LD_0LC1RA_---0RD_1RE1LF_0RF1RD_1LG0RB_0LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1LA_---0LD_1LE1RF_0LF1LD_1RG0LB_0RD0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_52 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1LG_0RF---_1RG1LC_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD0LB_1RA1RG_0LF---_1LG1RC_0LA1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_53 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RF1RD_1LA1LG_0RF---_1RG1LC_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1LE_1LF1LD_1RA1RG_0LF---_1LG1RC_0LA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_54 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RF1RD_1LA1LG_0RF---_1RG1RE_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0RC1LE_1LF1LD_1RA1RG_0LF---_1LG1LE_0LA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_55 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LA_0LE0RE_1LG1RF_0RD0RB_1LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC---_1LD0RA_0RE0LE_1RG1LF_0LD0LB_1RC0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_56 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE1RG_0LA0LE_0RE0RA_0RF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LF_1RE1LG_0RA0RE_0LE0LA_0LF0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_57 : ~halts (TM_from_str "1RB0LD_0RC0LB_0RD0RG_1LE0RE_0LF0LA_0LA1LB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RB_0LD0LG_1RE0LE_0RF0RA_0RA1RB_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_58 : ~halts (TM_from_str "1RB0LD_0RC0LC_0RD0RA_1LE---_1LF0LG_1RC1LB_1RF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RC_0LD0LA_1RE---_1RF0RG_1LC1RB_1LF1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_59 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RB_1LA0RG_0RE1LF_0LA0RB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LB_1RA0LG_0LE1RF_0RA0LB_1RA---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_60 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RB_1LA1RG_0RE1LF_0LA0RB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LB_1RA1LG_0LE1RF_0RA0LB_0RE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_61 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RB_1LA1RG_0RE1LF_0LA0RB_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LB_1RA1LG_0LE1RF_0RA0LB_1RC---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_62 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0LA_1RE1RC_1RF---_1LG0RD_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC0RA_1LE1LC_1LF---_1RG0LD_1LF0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_63 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD1LA_1LE0RG_1LF0LC_1RE0RB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD1RA_1RE0LG_1RF0RC_1LE0LB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_64 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD1RC_1LE0RF_1LA0LE_1RB1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD1LC_1RE0LF_1RA0RE_1LB1LG_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_65 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0LE_1RE0LD_1RA0RF_1LG0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0RE_1LE0RD_1LA0LF_1RG0LG_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_66 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RD_0LE0RF_1LA0LE_0RG---_1LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LD_0RE0LF_1RA0RE_0LG---_1RE0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_67 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RE_0LE0LC_1LA0RF_1RG---_0RD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LE_0RE0RC_1RA0LF_1LG---_0LD0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_68 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RF_0LE0RG_1LA0LE_0LE1RD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LF_0RE0LG_1RA0RE_0RE1LD_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_69 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RF_0LE0RG_1LA0LE_0LG1RD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LF_0RE0LG_1RA0RE_0RG1LD_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_70 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LE_1LB0LF_1RA---_1RG0LB_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RE_1RB0RF_1LA---_1LG0RB_1LF0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_71 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1RG_1RE0LF_1LF0RD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1LG_1LE0RF_1RF0LD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_72 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD0RE_1LA1LE_1LA0RF_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD0LE_1RA1RE_1RA0LF_1LG1LC_---0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_73 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RF_1LE0RG_0LA0LD_1LA---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LF_1RE0LG_0RA0RD_1RA---_0LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_74 : ~halts (TM_from_str "1RB0LD_0RC0RD_0RD0RG_0LE0RA_1LF1LD_0LA0LF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LD_0LD0LG_0RE0LA_1RF1RD_0RA0RF_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_75 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA1RF_1RE0LB_1LE1LC_---0RG_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA1LF_1LE0RB_1RE1RC_---0LG_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_76 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0RG_1LE0LE_1RF0LC_0RA0LF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0LG_1RE0RE_1LF0RC_0LA0RF_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_77 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LA_1LA1LB_0RF0RD_---1RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RA_1RA1RB_0LF0LD_---1LG_1LF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_78 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LC_0LE1RC_1LA0RF_1RG---_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RC_0RE1LC_1RA0LF_1LG---_0LE0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_79 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LC_1LA0RF_1RD0RG_1LB1RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RC_1RA0LF_1LD0LG_1RB1LE_0LA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_80 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LA_1LA1RG_1LF---_0LC0RB_0LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0RA_1RA1LG_1RF---_0RC0LB_0RF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_016_81 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LG_1LA1LB_1RF1RG_0RA1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0RG_1RA1RB_1LF1LG_0LA1LE_0LE---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_82 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1LA0LG_0LA0LB_0RD---_1LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1RA0RG_0RA0RB_0LD---_1RE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_83 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1RF_1LA1LB_1RF1RG_0RA1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1LF_1RA1RB_1LF1LG_0LA1LE_0LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_84 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1RG_1LA1LF_1RF1LB_0RA1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1LG_1RA1RF_1LF1RB_0LA1LE_0LE---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_85 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_0LE1LG_1LA1RF_1RD---_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_0RE1RG_1RA1LF_1LD---_0RA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_86 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC1RA_0LA0LE_0RF1LD_0RG---_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC1LA_0RA0RE_0LF1RD_0LG---_1LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_87 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD---_1LE0RA_1LA0LB_1RF0RG_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD---_1RE0LA_1RA0RB_1LF0LG_0LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_88 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD---_1LE0RA_1LA0LB_1RF0RG_0RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD---_1RE0LA_1RA0RB_1LF0LG_0LA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_89 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0RG_1LF0LE_1RB0LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0LG_1RF0RE_1LB0RA_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_90 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0RG_1LF0LE_1RB0LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0LG_1RF0RE_1LB0RA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_91 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE0RA_0LB0LF_0LG1LE_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_1RE0LA_0RB0RF_0RG1RE_1LC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_92 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE0RA_1RD0LF_0LG1LE_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_1RE0LA_1LD0RF_0RG1RE_1LC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_93 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE0RA_1RD0LF_0LG1LE_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_1RE0LA_1LD0RF_0RG1RE_1LE0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_94 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LC_1LE1RG_---0LF_1LC0RA_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD0RC_1RE1LG_---0RF_1RC0LA_1LF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_016_95 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LC_1LE1RG_---0LF_1LC0RA_1RF1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD0RC_1RE1LG_---0RF_1RC0LA_1LF1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_016_96 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RC_1LE1LF_1LA1RE_0LC0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LC_1RE1RF_1RA1LE_0RC0LF_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_97 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RF_1RE0LB_1LF0LC_0LA0LF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LF_1LE0RB_1RF0RC_0RA0RF_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_016_98 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RF_1RE0LB_1LF0RC_0LA0LF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LF_1LE0RB_1RF0LC_0RA0RF_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_016_99 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RB0LE_1LB1RG_0RA0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RA1LF_1LB0RE_1RB1LG_0LA0LE_0RD---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
