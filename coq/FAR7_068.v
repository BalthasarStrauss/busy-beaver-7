(* FAR7_068.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 68/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 2%uint63); (6%uint63, 2%uint63); (7%uint63, 16%uint63); (34%uint63, 9%uint63); (8%uint63, 24%uint63); (39%uint63, 12%uint63); (40%uint63, 15%uint63); (11%uint63, 2%uint63); (47%uint63, 22%uint63); (10%uint63, 41%uint63); (18%uint63, 2%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (19%uint63, 2%uint63); (29%uint63, 2%uint63); (63%uint63, 31%uint63); (13%uint63, 44%uint63); (14%uint63, 45%uint63); (63%uint63, 32%uint63); (63%uint63, 32%uint63); (23%uint63, 2%uint63); (17%uint63, 52%uint63); (33%uint63, 2%uint63); (20%uint63, 55%uint63); (21%uint63, 56%uint63); (25%uint63, 2%uint63); (26%uint63, 2%uint63); (59%uint63, 43%uint63); (21%uint63, 56%uint63); (30%uint63, 2%uint63); (30%uint63, 2%uint63); (59%uint63, 46%uint63); (34%uint63, 49%uint63); (59%uint63, 48%uint63); (59%uint63, 50%uint63); (59%uint63, 51%uint63); (59%uint63, 53%uint63); (34%uint63, 57%uint63); (34%uint63, 58%uint63); (35%uint63, 2%uint63); (59%uint63, 53%uint63); (33%uint63, 2%uint63); (36%uint63, 2%uint63); (37%uint63, 2%uint63); (33%uint63, 2%uint63); (34%uint63, 58%uint63); (33%uint63, 2%uint63); (54%uint63, 2%uint63); (33%uint63, 2%uint63); (33%uint63, 2%uint63); (38%uint63, 2%uint63); (33%uint63, 2%uint63); (60%uint63, 41%uint63); (42%uint63, 2%uint63); (42%uint63, 2%uint63); (61%uint63, 2%uint63); (62%uint63, 2%uint63); (40%uint63, 15%uint63); (47%uint63, 22%uint63); (60%uint63, 41%uint63); (60%uint63, 41%uint63); (34%uint63, 58%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 3%uint63); (5%uint63, 2%uint63); (6%uint63, 2%uint63); (35%uint63, 9%uint63); (7%uint63, 16%uint63); (8%uint63, 21%uint63); (39%uint63, 12%uint63); (42%uint63, 13%uint63); (11%uint63, 2%uint63); (52%uint63, 20%uint63); (10%uint63, 41%uint63); (22%uint63, 2%uint63); (23%uint63, 2%uint63); (63%uint63, 24%uint63); (63%uint63, 25%uint63); (29%uint63, 2%uint63); (63%uint63, 26%uint63); (63%uint63, 28%uint63); (63%uint63, 28%uint63); (27%uint63, 2%uint63); (33%uint63, 2%uint63); (14%uint63, 49%uint63); (15%uint63, 50%uint63); (30%uint63, 2%uint63); (31%uint63, 2%uint63); (32%uint63, 2%uint63); (17%uint63, 53%uint63); (32%uint63, 2%uint63); (59%uint63, 40%uint63); (18%uint63, 55%uint63); (19%uint63, 56%uint63); (19%uint63, 56%uint63); (59%uint63, 44%uint63); (59%uint63, 45%uint63); (35%uint63, 51%uint63); (59%uint63, 46%uint63); (59%uint63, 47%uint63); (59%uint63, 48%uint63); (35%uint63, 58%uint63); (33%uint63, 2%uint63); (34%uint63, 2%uint63); (35%uint63, 60%uint63); (59%uint63, 48%uint63); (33%uint63, 2%uint63); (33%uint63, 2%uint63); (33%uint63, 2%uint63); (33%uint63, 2%uint63); (33%uint63, 2%uint63); (36%uint63, 2%uint63); (37%uint63, 2%uint63); (54%uint63, 2%uint63); (35%uint63, 60%uint63); (38%uint63, 2%uint63); (57%uint63, 41%uint63); (43%uint63, 2%uint63); (43%uint63, 2%uint63); (52%uint63, 20%uint63); (61%uint63, 2%uint63); (42%uint63, 13%uint63); (62%uint63, 2%uint63); (57%uint63, 41%uint63); (57%uint63, 41%uint63); (35%uint63, 60%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 3%uint63); (5%uint63, 2%uint63); (6%uint63, 2%uint63); (33%uint63, 9%uint63); (7%uint63, 16%uint63); (8%uint63, 23%uint63); (41%uint63, 12%uint63); (43%uint63, 13%uint63); (11%uint63, 2%uint63); (51%uint63, 19%uint63); (10%uint63, 34%uint63); (18%uint63, 2%uint63); (20%uint63, 2%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (32%uint63, 2%uint63); (63%uint63, 27%uint63); (14%uint63, 36%uint63); (24%uint63, 2%uint63); (15%uint63, 37%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (35%uint63, 2%uint63); (17%uint63, 42%uint63); (28%uint63, 2%uint63); (29%uint63, 2%uint63); (30%uint63, 2%uint63); (21%uint63, 45%uint63); (22%uint63, 46%uint63); (22%uint63, 46%uint63); (30%uint63, 2%uint63); (59%uint63, 48%uint63); (33%uint63, 49%uint63); (38%uint63, 2%uint63); (59%uint63, 50%uint63); (39%uint63, 2%uint63); (40%uint63, 2%uint63); (59%uint63, 52%uint63); (59%uint63, 53%uint63); (59%uint63, 54%uint63); (33%uint63, 56%uint63); (44%uint63, 2%uint63); (33%uint63, 57%uint63); (59%uint63, 55%uint63); (47%uint63, 2%uint63); (47%uint63, 2%uint63); (59%uint63, 55%uint63); (35%uint63, 2%uint63); (58%uint63, 2%uint63); (35%uint63, 2%uint63); (33%uint63, 57%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (35%uint63, 2%uint63); (58%uint63, 2%uint63); (58%uint63, 2%uint63); (60%uint63, 34%uint63); (43%uint63, 13%uint63); (51%uint63, 19%uint63); (33%uint63, 57%uint63); (33%uint63, 57%uint63); (33%uint63, 57%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (59%uint63, 31%uint63); (61%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (53%uint63, 30%uint63); (55%uint63, 30%uint63); (55%uint63, 30%uint63); (12%uint63, 11%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (48%uint63, 3%uint63); (12%uint63, 43%uint63); (48%uint63, 3%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (49%uint63, 3%uint63); (12%uint63, 46%uint63); (50%uint63, 3%uint63); (12%uint63, 47%uint63); (51%uint63, 3%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (21%uint63, 30%uint63); (3%uint63, 6%uint63); (3%uint63, 7%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (3%uint63, 8%uint63); (27%uint63, 30%uint63); (3%uint63, 9%uint63); (3%uint63, 11%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (3%uint63, 19%uint63); (4%uint63, 5%uint63); (10%uint63, 5%uint63); (12%uint63, 5%uint63); (13%uint63, 5%uint63); (14%uint63, 5%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (20%uint63, 5%uint63); (20%uint63, 5%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (3%uint63, 54%uint63); (3%uint63, 55%uint63); (3%uint63, 56%uint63); (3%uint63, 57%uint63); (3%uint63, 58%uint63); (3%uint63, 59%uint63); (3%uint63, 59%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (3%uint63, 46%uint63); (3%uint63, 47%uint63); (3%uint63, 48%uint63); (3%uint63, 19%uint63); (3%uint63, 48%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (39%uint63, 5%uint63); (40%uint63, 5%uint63); (41%uint63, 5%uint63); (42%uint63, 5%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (2%uint63, 6%uint63); (2%uint63, 8%uint63); (25%uint63, 5%uint63); (31%uint63, 7%uint63); (15%uint63, 62%uint63); (36%uint63, 9%uint63); (16%uint63, 63%uint63); (37%uint63, 10%uint63); (38%uint63, 11%uint63); (39%uint63, 12%uint63); (40%uint63, 13%uint63); (41%uint63, 14%uint63); (41%uint63, 14%uint63); (2%uint63, 17%uint63); (2%uint63, 18%uint63); (19%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 21%uint63); (2%uint63, 22%uint63); (23%uint63, 63%uint63); (24%uint63, 63%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 32%uint63); (28%uint63, 63%uint63); (29%uint63, 63%uint63); (2%uint63, 30%uint63); (2%uint63, 30%uint63); (29%uint63, 63%uint63); (2%uint63, 33%uint63); (34%uint63, 63%uint63); (35%uint63, 63%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (61%uint63, 63%uint63); (61%uint63, 63%uint63); (47%uint63, 63%uint63); (48%uint63, 63%uint63); (53%uint63, 63%uint63); (2%uint63, 49%uint63); (2%uint63, 51%uint63); (61%uint63, 63%uint63); (55%uint63, 63%uint63); (61%uint63, 63%uint63); (55%uint63, 63%uint63); (2%uint63, 54%uint63); (61%uint63, 63%uint63); (2%uint63, 54%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (2%uint63, 22%uint63); (25%uint63, 5%uint63); (25%uint63, 5%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (28%uint63, 3%uint63); (6%uint63, 15%uint63); (33%uint63, 5%uint63); (8%uint63, 16%uint63); (34%uint63, 7%uint63); (10%uint63, 27%uint63); (38%uint63, 9%uint63); (13%uint63, 35%uint63); (45%uint63, 11%uint63); (17%uint63, 36%uint63); (19%uint63, 37%uint63); (47%uint63, 12%uint63); (20%uint63, 14%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (52%uint63, 18%uint63); (24%uint63, 44%uint63); (56%uint63, 21%uint63); (33%uint63, 29%uint63); (26%uint63, 53%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (60%uint63, 25%uint63); (26%uint63, 53%uint63); (60%uint63, 25%uint63); (30%uint63, 14%uint63); (28%uint63, 43%uint63); (8%uint63, 57%uint63); (33%uint63, 39%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (28%uint63, 46%uint63); (28%uint63, 50%uint63); (40%uint63, 14%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (28%uint63, 55%uint63); (8%uint63, 59%uint63); (33%uint63, 49%uint63); (33%uint63, 51%uint63); (33%uint63, 54%uint63); (63%uint63, 15%uint63); (48%uint63, 14%uint63); (28%uint63, 62%uint63); (63%uint63, 15%uint63); (28%uint63, 62%uint63); (33%uint63, 54%uint63); (8%uint63, 59%uint63); (63%uint63, 15%uint63); (8%uint63, 59%uint63); (28%uint63, 62%uint63); (48%uint63, 14%uint63); (8%uint63, 59%uint63); (63%uint63, 15%uint63); (28%uint63, 62%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (28%uint63, 62%uint63); (10%uint63, 27%uint63); (63%uint63, 15%uint63); (34%uint63, 61%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (26%uint63, 3%uint63); (7%uint63, 15%uint63); (33%uint63, 5%uint63); (8%uint63, 16%uint63); (11%uint63, 28%uint63); (34%uint63, 6%uint63); (40%uint63, 9%uint63); (13%uint63, 35%uint63); (18%uint63, 37%uint63); (45%uint63, 10%uint63); (21%uint63, 38%uint63); (51%uint63, 12%uint63); (20%uint63, 14%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (25%uint63, 44%uint63); (55%uint63, 17%uint63); (27%uint63, 53%uint63); (33%uint63, 29%uint63); (58%uint63, 19%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (27%uint63, 53%uint63); (60%uint63, 24%uint63); (26%uint63, 43%uint63); (60%uint63, 24%uint63); (30%uint63, 14%uint63); (8%uint63, 56%uint63); (33%uint63, 36%uint63); (8%uint63, 57%uint63); (8%uint63, 59%uint63); (26%uint63, 48%uint63); (26%uint63, 52%uint63); (39%uint63, 14%uint63); (8%uint63, 59%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (33%uint63, 46%uint63); (26%uint63, 54%uint63); (33%uint63, 49%uint63); (33%uint63, 50%uint63); (7%uint63, 15%uint63); (47%uint63, 14%uint63); (26%uint63, 62%uint63); (8%uint63, 59%uint63); (33%uint63, 50%uint63); (7%uint63, 15%uint63); (8%uint63, 59%uint63); (8%uint63, 59%uint63); (26%uint63, 63%uint63); (7%uint63, 15%uint63); (47%uint63, 14%uint63); (7%uint63, 15%uint63); (26%uint63, 63%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (11%uint63, 28%uint63); (7%uint63, 15%uint63); (7%uint63, 15%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (26%uint63, 3%uint63); (6%uint63, 15%uint63); (33%uint63, 5%uint63); (8%uint63, 16%uint63); (34%uint63, 7%uint63); (11%uint63, 28%uint63); (39%uint63, 9%uint63); (13%uint63, 35%uint63); (18%uint63, 37%uint63); (45%uint63, 10%uint63); (19%uint63, 38%uint63); (49%uint63, 12%uint63); (21%uint63, 14%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (24%uint63, 44%uint63); (53%uint63, 17%uint63); (57%uint63, 20%uint63); (27%uint63, 54%uint63); (33%uint63, 29%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (60%uint63, 25%uint63); (27%uint63, 54%uint63); (26%uint63, 43%uint63); (60%uint63, 25%uint63); (32%uint63, 14%uint63); (8%uint63, 56%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (33%uint63, 36%uint63); (26%uint63, 47%uint63); (26%uint63, 51%uint63); (40%uint63, 14%uint63); (8%uint63, 59%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (26%uint63, 55%uint63); (33%uint63, 46%uint63); (33%uint63, 50%uint63); (33%uint63, 52%uint63); (6%uint63, 15%uint63); (48%uint63, 14%uint63); (26%uint63, 61%uint63); (8%uint63, 59%uint63); (6%uint63, 15%uint63); (33%uint63, 52%uint63); (26%uint63, 63%uint63); (8%uint63, 59%uint63); (6%uint63, 15%uint63); (8%uint63, 59%uint63); (26%uint63, 63%uint63); (48%uint63, 14%uint63); (6%uint63, 15%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (6%uint63, 15%uint63); (11%uint63, 28%uint63); (6%uint63, 15%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (43%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (49%uint63, 24%uint63); (50%uint63, 25%uint63); (60%uint63, 26%uint63); (60%uint63, 27%uint63); (60%uint63, 28%uint63); (60%uint63, 29%uint63); (60%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (52%uint63, 32%uint63); (15%uint63, 37%uint63); (14%uint63, 31%uint63); (19%uint63, 48%uint63); (53%uint63, 38%uint63); (52%uint63, 46%uint63); (52%uint63, 47%uint63); (16%uint63, 34%uint63); (18%uint63, 33%uint63); (52%uint63, 56%uint63); (52%uint63, 57%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (43%uint63, 51%uint63); (43%uint63, 54%uint63); (43%uint63, 55%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (20%uint63, 10%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (12%uint63, 30%uint63); (45%uint63, 23%uint63); (60%uint63, 27%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (14%uint63, 58%uint63); (14%uint63, 59%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (43%uint63, 55%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 37%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 39%uint63); (7%uint63, 40%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 49%uint63); (11%uint63, 54%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 60%uint63); (15%uint63, 62%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 63%uint63); (19%uint63, 63%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 63%uint63); (30%uint63, 62%uint63); (32%uint63, 62%uint63); (32%uint63, 62%uint63); (2%uint63, 41%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 22%uint63); (2%uint63, 17%uint63); (2%uint63, 23%uint63); (2%uint63, 17%uint63); (2%uint63, 50%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (34%uint63, 37%uint63); (2%uint63, 23%uint63); (35%uint63, 37%uint63); (36%uint63, 37%uint63); (27%uint63, 54%uint63); (2%uint63, 50%uint63); (29%uint63, 54%uint63); (31%uint63, 54%uint63); (24%uint63, 40%uint63); (25%uint63, 40%uint63); (26%uint63, 40%uint63); (38%uint63, 54%uint63); (53%uint63, 37%uint63); (38%uint63, 54%uint63); (28%uint63, 40%uint63); (33%uint63, 40%uint63); (2%uint63, 51%uint63); (55%uint63, 37%uint63); (2%uint63, 52%uint63); (2%uint63, 57%uint63); (42%uint63, 40%uint63); (2%uint63, 59%uint63); (42%uint63, 40%uint63); (56%uint63, 37%uint63); (2%uint63, 59%uint63); (58%uint63, 37%uint63); (61%uint63, 37%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (10%uint63, 5%uint63); (6%uint63, 34%uint63); (9%uint63, 34%uint63); (11%uint63, 34%uint63); (7%uint63, 45%uint63); (31%uint63, 8%uint63); (12%uint63, 34%uint63); (13%uint63, 46%uint63); (32%uint63, 58%uint63); (15%uint63, 47%uint63); (16%uint63, 48%uint63); (36%uint63, 14%uint63); (17%uint63, 34%uint63); (37%uint63, 18%uint63); (38%uint63, 19%uint63); (22%uint63, 48%uint63); (20%uint63, 34%uint63); (21%uint63, 34%uint63); (24%uint63, 48%uint63); (25%uint63, 48%uint63); (42%uint63, 23%uint63); (26%uint63, 34%uint63); (53%uint63, 27%uint63); (54%uint63, 28%uint63); (29%uint63, 48%uint63); (30%uint63, 34%uint63); (30%uint63, 34%uint63); (54%uint63, 28%uint63); (29%uint63, 48%uint63); (33%uint63, 58%uint63); (32%uint63, 60%uint63); (32%uint63, 61%uint63); (43%uint63, 49%uint63); (32%uint63, 61%uint63); (35%uint63, 58%uint63); (39%uint63, 58%uint63); (40%uint63, 58%uint63); (32%uint63, 61%uint63); (32%uint63, 61%uint63); (31%uint63, 51%uint63); (44%uint63, 58%uint63); (41%uint63, 45%uint63); (32%uint63, 61%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (9%uint63, 34%uint63); (57%uint63, 52%uint63); (32%uint63, 61%uint63); (12%uint63, 34%uint63); (62%uint63, 55%uint63); (50%uint63, 58%uint63); (50%uint63, 58%uint63); (62%uint63, 56%uint63); (62%uint63, 59%uint63); (41%uint63, 45%uint63); (11%uint63, 34%uint63); (62%uint63, 63%uint63); (11%uint63, 34%uint63); (11%uint63, 34%uint63); (41%uint63, 45%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 4%uint63); (7%uint63, 23%uint63); (13%uint63, 5%uint63); (10%uint63, 37%uint63); (14%uint63, 43%uint63); (15%uint63, 44%uint63); (8%uint63, 54%uint63); (34%uint63, 6%uint63); (20%uint63, 63%uint63); (16%uint63, 55%uint63); (25%uint63, 63%uint63); (26%uint63, 63%uint63); (32%uint63, 5%uint63); (18%uint63, 56%uint63); (19%uint63, 57%uint63); (36%uint63, 9%uint63); (29%uint63, 63%uint63); (39%uint63, 11%uint63); (40%uint63, 12%uint63); (24%uint63, 57%uint63); (30%uint63, 63%uint63); (30%uint63, 63%uint63); (7%uint63, 38%uint63); (46%uint63, 17%uint63); (27%uint63, 57%uint63); (28%uint63, 57%uint63); (52%uint63, 21%uint63); (53%uint63, 22%uint63); (31%uint63, 57%uint63); (31%uint63, 57%uint63); (53%uint63, 22%uint63); (32%uint63, 5%uint63); (32%uint63, 5%uint63); (33%uint63, 5%uint63); (32%uint63, 5%uint63); (35%uint63, 5%uint63); (7%uint63, 38%uint63); (7%uint63, 45%uint63); (41%uint63, 5%uint63); (42%uint63, 5%uint63); (32%uint63, 5%uint63); (32%uint63, 5%uint63); (7%uint63, 38%uint63); (7%uint63, 38%uint63); (7%uint63, 47%uint63); (48%uint63, 5%uint63); (7%uint63, 49%uint63); (32%uint63, 5%uint63); (7%uint63, 51%uint63); (34%uint63, 60%uint63); (7%uint63, 59%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (32%uint63, 5%uint63); (7%uint63, 61%uint63); (15%uint63, 44%uint63); (7%uint63, 62%uint63); (7%uint63, 62%uint63); (7%uint63, 38%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (17%uint63, 3%uint63); (11%uint63, 7%uint63); (21%uint63, 5%uint63); (20%uint63, 12%uint63); (8%uint63, 6%uint63); (10%uint63, 6%uint63); (33%uint63, 9%uint63); (32%uint63, 28%uint63); (36%uint63, 13%uint63); (21%uint63, 14%uint63); (16%uint63, 6%uint63); (38%uint63, 37%uint63); (20%uint63, 23%uint63); (60%uint63, 24%uint63); (43%uint63, 19%uint63); (17%uint63, 15%uint63); (20%uint63, 27%uint63); (49%uint63, 37%uint63); (21%uint63, 18%uint63); (17%uint63, 22%uint63); (60%uint63, 24%uint63); (25%uint63, 6%uint63); (10%uint63, 6%uint63); (51%uint63, 50%uint63); (20%uint63, 27%uint63); (29%uint63, 6%uint63); (34%uint63, 6%uint63); (58%uint63, 56%uint63); (20%uint63, 27%uint63); (20%uint63, 27%uint63); (21%uint63, 26%uint63); (17%uint63, 22%uint63); (43%uint63, 45%uint63); (20%uint63, 27%uint63); (17%uint63, 22%uint63); (48%uint63, 6%uint63); (21%uint63, 30%uint63); (60%uint63, 24%uint63); (60%uint63, 24%uint63); (60%uint63, 24%uint63); (60%uint63, 24%uint63); (17%uint63, 22%uint63); (60%uint63, 24%uint63); (49%uint63, 37%uint63); (20%uint63, 27%uint63); (60%uint63, 24%uint63); (43%uint63, 61%uint63); (21%uint63, 31%uint63); (63%uint63, 37%uint63); (17%uint63, 22%uint63); (20%uint63, 62%uint63); (58%uint63, 56%uint63); (60%uint63, 24%uint63); (58%uint63, 56%uint63); (63%uint63, 37%uint63); (58%uint63, 56%uint63); (17%uint63, 22%uint63); (20%uint63, 62%uint63); (21%uint63, 14%uint63); (49%uint63, 37%uint63); (53%uint63, 6%uint63); (21%uint63, 35%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (12%uint63, 59%uint63); (18%uint63, 48%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (18%uint63, 57%uint63); (18%uint63, 57%uint63); (20%uint63, 10%uint63); (14%uint63, 42%uint63); (16%uint63, 47%uint63); (14%uint63, 52%uint63); (14%uint63, 53%uint63); (14%uint63, 54%uint63); (14%uint63, 55%uint63); (14%uint63, 56%uint63); (14%uint63, 56%uint63); (15%uint63, 35%uint63); (16%uint63, 49%uint63); (16%uint63, 50%uint63); (16%uint63, 51%uint63); (16%uint63, 51%uint63); (17%uint63, 22%uint63); (19%uint63, 33%uint63); (17%uint63, 31%uint63); (17%uint63, 32%uint63); (17%uint63, 32%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (15%uint63, 45%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (19%uint63, 33%uint63); (58%uint63, 23%uint63); (13%uint63, 34%uint63); (58%uint63, 24%uint63); (58%uint63, 25%uint63); (58%uint63, 26%uint63); (58%uint63, 27%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (15%uint63, 40%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (15%uint63, 53%uint63); (15%uint63, 54%uint63); (15%uint63, 54%uint63); (13%uint63, 37%uint63); (20%uint63, 10%uint63); (17%uint63, 38%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (13%uint63, 46%uint63); (13%uint63, 47%uint63); (13%uint63, 47%uint63); (14%uint63, 21%uint63); (18%uint63, 41%uint63); (12%uint63, 27%uint63); (16%uint63, 29%uint63); (19%uint63, 28%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (14%uint63, 24%uint63); (14%uint63, 25%uint63); (14%uint63, 26%uint63); (14%uint63, 26%uint63); (17%uint63, 55%uint63); (17%uint63, 56%uint63); (17%uint63, 56%uint63); (16%uint63, 48%uint63); (16%uint63, 49%uint63); (16%uint63, 50%uint63); (16%uint63, 50%uint63); (18%uint63, 57%uint63); (18%uint63, 57%uint63); (19%uint63, 28%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (12%uint63, 35%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (41%uint63, 2%uint63); (43%uint63, 3%uint63); (44%uint63, 4%uint63); (45%uint63, 5%uint63); (46%uint63, 6%uint63); (47%uint63, 7%uint63); (61%uint63, 8%uint63); (62%uint63, 9%uint63); (63%uint63, 10%uint63); (63%uint63, 10%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (12%uint63, 21%uint63); (45%uint63, 49%uint63); (45%uint63, 51%uint63); (53%uint63, 22%uint63); (45%uint63, 51%uint63); (55%uint63, 22%uint63); (45%uint63, 51%uint63); (57%uint63, 22%uint63); (45%uint63, 51%uint63); (59%uint63, 22%uint63); (45%uint63, 51%uint63); (30%uint63, 23%uint63); (41%uint63, 32%uint63); (31%uint63, 23%uint63); (41%uint63, 34%uint63); (41%uint63, 36%uint63); (41%uint63, 38%uint63); (41%uint63, 38%uint63); (41%uint63, 38%uint63); (59%uint63, 22%uint63); (16%uint63, 25%uint63); (59%uint63, 22%uint63); (16%uint63, 25%uint63); (33%uint63, 23%uint63); (44%uint63, 4%uint63); (35%uint63, 23%uint63); (44%uint63, 4%uint63); (37%uint63, 23%uint63); (44%uint63, 4%uint63); (39%uint63, 23%uint63); (44%uint63, 4%uint63); (39%uint63, 23%uint63); (41%uint63, 38%uint63); (41%uint63, 38%uint63); (41%uint63, 38%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (51%uint63, 2%uint63); (53%uint63, 3%uint63); (55%uint63, 4%uint63); (57%uint63, 5%uint63); (57%uint63, 6%uint63); (57%uint63, 7%uint63); (57%uint63, 8%uint63); (57%uint63, 9%uint63); (57%uint63, 10%uint63); (57%uint63, 10%uint63); (54%uint63, 31%uint63); (56%uint63, 33%uint63); (56%uint63, 35%uint63); (56%uint63, 37%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (56%uint63, 38%uint63); (55%uint63, 43%uint63); (54%uint63, 31%uint63); (55%uint63, 45%uint63); (54%uint63, 31%uint63); (55%uint63, 47%uint63); (54%uint63, 31%uint63); (55%uint63, 49%uint63); (54%uint63, 31%uint63); (54%uint63, 31%uint63); (16%uint63, 58%uint63); (59%uint63, 23%uint63); (16%uint63, 60%uint63); (61%uint63, 23%uint63); (15%uint63, 24%uint63); (61%uint63, 23%uint63); (15%uint63, 24%uint63); (61%uint63, 23%uint63); (15%uint63, 24%uint63); (61%uint63, 23%uint63); (15%uint63, 24%uint63); (61%uint63, 23%uint63); (51%uint63, 2%uint63); (61%uint63, 23%uint63); (51%uint63, 2%uint63); (53%uint63, 40%uint63); (51%uint63, 2%uint63); (53%uint63, 42%uint63); (51%uint63, 2%uint63); (56%uint63, 38%uint63); (57%uint63, 39%uint63); (56%uint63, 38%uint63); (57%uint63, 41%uint63); (56%uint63, 38%uint63); (57%uint63, 41%uint63)].
Local Definition dfa_21 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (36%uint63, 2%uint63); (38%uint63, 3%uint63); (40%uint63, 4%uint63); (42%uint63, 5%uint63); (48%uint63, 6%uint63); (50%uint63, 7%uint63); (50%uint63, 8%uint63); (50%uint63, 9%uint63); (50%uint63, 10%uint63); (50%uint63, 10%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (59%uint63, 23%uint63); (61%uint63, 23%uint63); (54%uint63, 21%uint63); (61%uint63, 23%uint63); (54%uint63, 21%uint63); (61%uint63, 23%uint63); (36%uint63, 43%uint63); (61%uint63, 23%uint63); (36%uint63, 45%uint63); (61%uint63, 23%uint63); (36%uint63, 47%uint63); (61%uint63, 23%uint63); (36%uint63, 49%uint63); (56%uint63, 22%uint63); (54%uint63, 21%uint63); (58%uint63, 22%uint63); (54%uint63, 21%uint63); (60%uint63, 22%uint63); (36%uint63, 51%uint63); (62%uint63, 22%uint63); (36%uint63, 53%uint63); (62%uint63, 22%uint63); (38%uint63, 30%uint63); (62%uint63, 22%uint63); (38%uint63, 31%uint63); (62%uint63, 22%uint63); (40%uint63, 4%uint63); (62%uint63, 22%uint63); (40%uint63, 4%uint63); (42%uint63, 5%uint63); (40%uint63, 4%uint63); (42%uint63, 5%uint63); (40%uint63, 4%uint63); (50%uint63, 7%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_068_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0LE0LC_0LB1LE_0RG0RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LF1RD_0RE0RC_0RB1RE_0LG0LC_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_01 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RF0LD_1LE1LG_1RB0LE_---1RD_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LC_0LF0RD_1RE1RG_1LB0RE_---1LD_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_02 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RA0LD_0RA1LE_0LF1RF_0LB0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LC_1LA0RD_0LA1RE_0RF1LF_0RB0LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_03 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RA0LD_0RA1LE_0LF1RG_0LB0LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LC_1LA0RD_0LA1RE_0RF1LG_0RB0RF_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_1LB0LD_---1RF_0RG0LE_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RA0LD_1RB0RD_---1LF_0LG0RE_0LA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_1LB0LD_---1RF_0RG0RG_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RA0LD_1RB0RD_---1LF_0LG0LG_0LA1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_1LB0LD_---1RF_1LE0RG_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RA0LD_1RB0RD_---1LF_1RE0LG_0LA1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_068_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD0LB_1RB1RF_0RG1RF_1RA0LG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD0RB_1LB1LF_0LG1LF_1LA0RG_---1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD0LB_1RB1RF_0RG1RF_1RA1LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD0RB_1LB1LF_0LG1LF_1LA1RC_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD0LC_1LE0RA_1RA0RF_1LF0LG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD0RC_1RE0LA_1LA0LF_1RF0RG_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB1LD_1LB0LC_---1RF_1LA1RG_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB1RD_1RB0RC_---1LF_1RA1LG_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB1LD_1LB0LC_---1RF_1LA1RG_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB1RD_1RB0RC_---1LF_1RA1LG_1LA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LB1RG_1RF1LB_0RA0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE0RD_0RB1LG_1LF1RB_0LA0LD_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE1LD_1LB1RG_0RA0RG_---1LE_0RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE1RD_1RB1LG_0LA0LG_---1RE_0LE0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE1LD_1LB1RG_0RA0RG_---1RD_0RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE1RD_1RB1LG_0LA0LG_---1LD_0LE0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LA1LD_0LE1LG_1LC1LB_---1RG_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RA1RD_0RE1RG_1RC1RB_---1LG_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_16 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LA1LD_1RD0LE_1LC1LB_0RG1RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RA1RD_1LD0RE_1RC1RB_0LG1LA_---1LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_17 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LB_1RA1RE_0RA0LC_0RC0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RB_1LA1LE_0LA0RC_0LC0LG_0RC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_18 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1RF1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_19 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1RG1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_20 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1LA0RF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_21 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1LA1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_22 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1LD1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_23 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LD_1RE0LE_1LB0RA_---1RG_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RD_1LE0RE_1RB0LA_---1LG_1RG0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0RA_0RE0LG_1LA1RG_1LC0RC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0LA_0LE0RG_1RA1LG_1RC0LC_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_25 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB1LD_1LE0LC_1LA1RG_---1RE_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB1RD_1RE0RC_1RA1LG_---1LE_1LA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_26 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_27 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_28 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_29 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_30 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_31 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_32 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD1LB_0RE0LC_1RF1RE_0RA0LE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD1RB_0LE0RC_1LF1LE_0LA0RE_---0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_33 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD1LB_0RE0LC_1RF1RE_0RA1RF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD1RB_0LE0RC_1LF1LE_0LA1LF_---0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_34 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LG1LD_0RE0LB_---0RF_1LB1RA_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RG1RD_0LE0RB_---0LF_1RB1LA_1LA1RD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_35 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1LB_1LE1RD_1RF0LB_---0RA_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1RB_1RE1LD_1LF0RB_---0LA_1LF0RD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_36 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LD_1RE1LB_1LF0RA_---0LC_0RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA0RD_1LE1RB_1RF0LA_---0RC_0LF1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_37 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RE0LD_1LB0RA_---0RF_1RD0RC_0RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LE0RD_1RB0LA_---0LF_1LD0LC_0LB0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_38 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF1LD_1LE0RF_0LC0LE_0RA0RC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF1RD_1RE0LF_0RC0RE_0LA0LC_---0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_39 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LF0RA_0RE1RD_1RC0RG_1LE0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RA_1RF0LA_0LE1LD_1LC0LG_1RE0RF_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_40 : ~halts (TM_from_str "1RB1RD_1LC1LB_0LD0LB_1LE0RF_0RA1RE_1RG0LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RB_0RD0RB_1RE0LF_0LA1LE_1LG0RD_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_41 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RE1RD_0RG1RF_1RC0RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LE1LD_0LG1LF_1LC0LA_---0LF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_42 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LF0RA_0RE1RD_1RC0RG_1LE0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RD_1RF0LA_0LE1LD_1LC0LG_1RE0RF_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_43 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD0LB_0LC0RE_1RF1RG_0RA1RE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LD0RB_0RC0LE_1LF1LG_0LA1LE_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_44 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1RC0RG_0LF0LE_0LB0RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1LC0LG_0RF0RE_0RB0LD_1LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_45 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1RC0RG_0LF0LE_0LB0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1LC0LG_0RF0RE_0RB0LG_1LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_46 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1RC1LG_0LF0LE_0LB0RD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1LC1RG_0RF0RE_0RB0LD_---0LF") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_47 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1RC1LG_0LF0LE_0LB0RD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1LC1RG_0RF0RE_0RB0LD_---1LF") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_48 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1RC1RG_0LF0LE_0LB0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1LC1LG_0RF0RE_0RB0LD_0RF---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_49 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LD0RD_1RE1LE_1LB0RG_1RA0LC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1RF_0RD0LD_1LE1RE_1RB0LG_1LA0RC_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_50 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF0RA_0RE1LB_1RC0RG_1LE0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF0LA_0LE1RB_1LC0LG_1RE0RF_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_51 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF0RA_0RE1RD_1RC0RG_1LE0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF0LA_0LE1LD_1LC0LG_1RE0RF_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_52 : ~halts (TM_from_str "1RB1RD_1LC1RC_1LD0RA_1LE0LE_1RF1LC_0RD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LC_1RD0LA_1RE0RE_1LF1RC_0LD0LG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_53 : ~halts (TM_from_str "1RB1RD_1LC1RC_1LD0RA_1LE0LE_1RF1LC_0RD1RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LC_1RD0LA_1RE0RE_1LF1RC_0LD1LG_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_54 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LF0RA_0RE1RD_1RC0RG_1LE0LF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LD_1RF0LA_0LE1LD_1LC0LG_1RE0RF_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_55 : ~halts (TM_from_str "1RB1RD_1LC1RF_---1LD_1LE1LG_1RF0LD_0RC0RA_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_---1RD_1RE1RG_1LF0RD_0LC0LA_1RE0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_56 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RA0RD_1RE0LE_0LB1RG_1LB0RF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LA0LD_1LE0RE_0RB1LG_1RB0LF_0LC---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_57 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RC1LD_0RE1LG_---1RB_1RA0RB_0LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LC1RD_0LE1RG_---1LB_1LA0LB_0RF0RG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_58 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_0RE1LG_---1RB_1RA0RB_0LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LE1RD_0LE1RG_---1LB_1LA0LB_0RF0RG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_59 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_0LE0LB_1RA0RG_0LA1RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RC_0RE0RB_1LA0LG_0RA1LE_1LB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_60 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_0LE0LB_1RA0RG_0LE1RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RC_0RE0RB_1LA0LG_0RE1LE_1LB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_61 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0LE1RF_1RE0LC_0RA---_1RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0RE1LF_1LE0RC_0LA---_1LB1RC") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_62 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD1LB_1LE0RA_1LF0RF_1RA0RD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD1RB_1RE0LA_1RF0LF_1LA0LD_---0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_63 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF0RD_1RA0RE_1LB0LC_1RC1LE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF0LD_1LA0LE_1RB0RC_1LC1RE_---0RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_64 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1LB0RC_---0RF_0RA1LD_1LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_1RB0LC_---0LF_0LA1RD_1RC0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_65 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1LF_1LC1RE_0RF0LG_0LG0RA_0LC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC---_0LD1RF_1RC1LE_0LF0RG_0RG0LA_0RC0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_66 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RA_0LE0RE_1LF1LE_0LA0RG_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC---_1RA0LA_0RE0LE_1RF1RE_0RA0LG_0LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_67 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0LG_1LE0RA_1RD1RF_0LC1LC_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0RG_1RE0LA_1LD1LF_0RC1RC_0RF0RD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_68 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RE_0LG1LE_1RA0LF_1RB1LD_0LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LE_0RG1RE_1LA0RF_1LB1RD_0RE0LB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_69 : ~halts (TM_from_str "1RB1RD_1RC0LC_1RD1RF_1LE0RC_1LB0LE_0LD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RC_1LD1LF_1RE0LC_1RB0RE_0RD0LG_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_70 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0RF_1LE0LC_1LB0LE_0RC1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RD_0RA0LF_1RE0RC_1RB0RE_0LC1LG_1LB---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_71 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1RG_1RE0RF_1LB1LF_0LB0RA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1LG_1LE0LF_1RB1RF_0RB0LA_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_72 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA1RB_---0RE_1LF0RA_1LC1LG_0LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RA1LB_---0LE_1RF0LA_1RC1RG_0RB1RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_73 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA0RF_1LE---_1LB0LE_0RC1RA_1LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA0LF_1RE---_1RB0RE_0LC1LA_1RE0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_74 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA0RF_1LE---_1LB0LE_0RC1RA_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA0LF_1RE---_1RB0RE_0LC1LA_1LA0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_068_75 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD0RF_0LF0LE_1RA1LD_0RA0RB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD0LF_0RF0RE_1LA1RD_0LA0LB_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_76 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0RE_0RB0LC_0LF1RF_1LG---_1LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0LE_0LB0RC_0RF1LF_1RG---_1RD0RB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_77 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RA_0RF1LE_0RF0LC_1RG0LG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD0LA_0LF1RE_0LF0RC_1LG0RG_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_78 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0LC_1RG1LE_0RA1LF_0LE1LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RD0RC_1LG1RE_0LA1RF_0RE1RA_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_79 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0LC_1RG1LE_0RA1LF_0LE1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RD0RC_1LG1RE_0LA1RF_0RE1RA_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_80 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0RF_1LE0LE_1LB0LC_0RA0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RD0LF_1RE0RE_1RB0RC_0LA0LG_0RE---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_068_81 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD1RF_1LE0LE_1LB0LC_0LF0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LB_0RD1LF_1RE0RE_1RB0RC_0RF0LG_0LA---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_82 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_---1LC_1RF0RA_1RG0LE_0RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RC_---1RC_1LF0LA_1LG0RE_0LB0RB") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_83 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_---1LE_1RG0LF_1LC0RA_0RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RC_---1RE_1LG0RF_1RC0LA_0LF0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_84 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RG1LC_1RA1LF_0LE0LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0LD_0LG1RC_1LA1RF_0RE0RB_---0RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_85 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_1RG1LC_1RA1LF_0LE0LB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0LD_1LG1RC_1LA1RF_0RE0RB_---1LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_86 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD0RA_1RG0LE_0LC0LF_1LA0RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD0LA_1LG0RE_0RC0RF_1RA0LE_---1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_87 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD0RA_1RG0LE_0LC0LF_1LA1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD0LA_1LG0RE_0RC0RF_1RA1RD_---1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_88 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD0RD_1RA0LE_1LG0RF_0LC---_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD0LD_1LA0RE_1RG0LF_0RC---_1LG0LC") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_89 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD0RG_1RA0LE_1LF1LD_1RF0RC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD0LG_1LA0RE_1RF1RD_1LF0LC_1LA---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_90 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1LF_0LC1LE_1LA1LD_0RG0LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA1RF_0RC1RE_1RA1RD_0LG0RE_---0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_91 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LC_---1LE_0RF0LF_1LC0RA_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RC_---1RE_0LF0RF_1RC0LA_1LE0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_068_92 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LF_0RD1RE_1LC0RA_1LF1LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RF_0LD1LE_1RC0LA_1RF1RE_---1LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_93 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RC_---0LE_1LC1LF_1RD1LE_0RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0LC_---0RE_1RC1RF_1LD1RE_0LA0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_94 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_0RF1LC_1LC0RA_---0LA_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_0LF1RC_1RC0LA_---0RA_0RA1LE") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_95 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_0RF1LC_1LC0RA_---0LA_1LD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_0LF1RC_1RC0LA_---0RA_1RD1LE") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_96 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RF1LC_1LC0RA_---1RC_1LD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_1LF1RC_1RC0LA_---1LC_1RD1LE") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_068_97 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RD_1RA0LE_1LF1LD_1RF0RC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LD_1LA0RE_1RF1RD_1LF0LC_1RF---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_98 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RA_0RC0LE_0LC0LF_1LA0LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LA_0LC0RE_0RC0RF_1RA0RB_0LD---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_068_99 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LB0RA_1RA0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1LC1RB_0RB0LA_1LA0RE_1LF1RE_0LG1RD_---0LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
