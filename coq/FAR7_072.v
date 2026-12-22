(* FAR7_072.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 72/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 7%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (9%uint63, 16%uint63); (10%uint63, 17%uint63); (2%uint63, 8%uint63); (6%uint63, 20%uint63); (18%uint63, 25%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (27%uint63, 59%uint63); (28%uint63, 60%uint63); (26%uint63, 35%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (14%uint63, 20%uint63); (15%uint63, 20%uint63); (2%uint63, 29%uint63); (2%uint63, 13%uint63); (19%uint63, 33%uint63); (40%uint63, 50%uint63); (18%uint63, 25%uint63); (18%uint63, 25%uint63); (2%uint63, 38%uint63); (24%uint63, 20%uint63); (2%uint63, 37%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (28%uint63, 60%uint63); (45%uint63, 60%uint63); (46%uint63, 60%uint63); (2%uint63, 21%uint63); (32%uint63, 41%uint63); (51%uint63, 50%uint63); (36%uint63, 20%uint63); (2%uint63, 47%uint63); (28%uint63, 60%uint63); (18%uint63, 25%uint63); (2%uint63, 34%uint63); (2%uint63, 56%uint63); (39%uint63, 53%uint63); (51%uint63, 50%uint63); (62%uint63, 60%uint63); (63%uint63, 60%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (18%uint63, 25%uint63); (2%uint63, 47%uint63); (51%uint63, 50%uint63); (48%uint63, 20%uint63); (2%uint63, 56%uint63); (2%uint63, 42%uint63); (52%uint63, 53%uint63); (2%uint63, 23%uint63); (2%uint63, 23%uint63); (28%uint63, 60%uint63); (26%uint63, 35%uint63); (26%uint63, 35%uint63); (54%uint63, 20%uint63); (55%uint63, 20%uint63); (63%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 61%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (15%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (2%uint63, 14%uint63); (19%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (42%uint63, 23%uint63); (44%uint63, 24%uint63); (45%uint63, 25%uint63); (47%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (19%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 62%uint63); (2%uint63, 59%uint63); (2%uint63, 63%uint63); (2%uint63, 59%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (37%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (39%uint63, 21%uint63); (33%uint63, 21%uint63); (41%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (43%uint63, 21%uint63); (46%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (14%uint63, 8%uint63); (22%uint63, 9%uint63); (5%uint63, 4%uint63); (23%uint63, 10%uint63); (5%uint63, 6%uint63); (28%uint63, 15%uint63); (11%uint63, 16%uint63); (11%uint63, 21%uint63); (5%uint63, 12%uint63); (42%uint63, 19%uint63); (43%uint63, 20%uint63); (5%uint63, 13%uint63); (44%uint63, 27%uint63); (37%uint63, 24%uint63); (23%uint63, 30%uint63); (23%uint63, 31%uint63); (11%uint63, 32%uint63); (11%uint63, 34%uint63); (38%uint63, 33%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (28%uint63, 46%uint63); (43%uint63, 39%uint63); (43%uint63, 40%uint63); (44%uint63, 49%uint63); (5%uint63, 29%uint63); (43%uint63, 48%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (54%uint63, 50%uint63); (28%uint63, 51%uint63); (57%uint63, 52%uint63); (23%uint63, 53%uint63); (23%uint63, 55%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (43%uint63, 61%uint63); (5%uint63, 35%uint63); (5%uint63, 36%uint63); (5%uint63, 41%uint63); (43%uint63, 40%uint63); (44%uint63, 27%uint63); (43%uint63, 40%uint63); (11%uint63, 34%uint63); (44%uint63, 49%uint63); (28%uint63, 51%uint63); (44%uint63, 27%uint63); (28%uint63, 51%uint63); (11%uint63, 63%uint63); (5%uint63, 45%uint63); (11%uint63, 63%uint63); (23%uint63, 31%uint63); (5%uint63, 47%uint63); (23%uint63, 31%uint63); (57%uint63, 52%uint63); (57%uint63, 52%uint63); (11%uint63, 34%uint63); (23%uint63, 55%uint63); (38%uint63, 33%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (29%uint63, 3%uint63); (4%uint63, 58%uint63); (5%uint63, 63%uint63); (31%uint63, 6%uint63); (35%uint63, 7%uint63); (8%uint63, 63%uint63); (9%uint63, 63%uint63); (37%uint63, 10%uint63); (39%uint63, 11%uint63); (14%uint63, 63%uint63); (15%uint63, 63%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (41%uint63, 12%uint63); (42%uint63, 13%uint63); (43%uint63, 18%uint63); (44%uint63, 19%uint63); (20%uint63, 63%uint63); (20%uint63, 63%uint63); (44%uint63, 19%uint63); (35%uint63, 57%uint63); (35%uint63, 59%uint63); (35%uint63, 59%uint63); (35%uint63, 59%uint63); (35%uint63, 59%uint63); (35%uint63, 59%uint63); (35%uint63, 59%uint63); (39%uint63, 36%uint63); (29%uint63, 48%uint63); (39%uint63, 45%uint63); (29%uint63, 49%uint63); (56%uint63, 63%uint63); (39%uint63, 46%uint63); (56%uint63, 63%uint63); (29%uint63, 50%uint63); (60%uint63, 63%uint63); (29%uint63, 51%uint63); (39%uint63, 47%uint63); (29%uint63, 52%uint63); (39%uint63, 47%uint63); (29%uint63, 53%uint63); (29%uint63, 54%uint63); (29%uint63, 55%uint63); (29%uint63, 55%uint63); (61%uint63, 63%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (21%uint63, 63%uint63); (22%uint63, 63%uint63); (23%uint63, 63%uint63); (24%uint63, 63%uint63); (25%uint63, 63%uint63); (26%uint63, 63%uint63); (27%uint63, 63%uint63); (27%uint63, 63%uint63); (44%uint63, 19%uint63); (28%uint63, 63%uint63); (4%uint63, 58%uint63); (30%uint63, 63%uint63); (42%uint63, 32%uint63); (42%uint63, 34%uint63); (42%uint63, 34%uint63); (4%uint63, 58%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 2%uint63); (12%uint63, 3%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 10%uint63); (13%uint63, 2%uint63); (14%uint63, 2%uint63); (15%uint63, 2%uint63); (16%uint63, 2%uint63); (17%uint63, 2%uint63); (18%uint63, 2%uint63); (19%uint63, 2%uint63); (20%uint63, 2%uint63); (20%uint63, 2%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 10%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (53%uint63, 2%uint63); (54%uint63, 2%uint63); (55%uint63, 2%uint63); (56%uint63, 2%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (21%uint63, 30%uint63); (3%uint63, 6%uint63); (3%uint63, 7%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (3%uint63, 8%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (3%uint63, 19%uint63); (4%uint63, 5%uint63); (11%uint63, 5%uint63); (12%uint63, 5%uint63); (13%uint63, 5%uint63); (14%uint63, 5%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (20%uint63, 5%uint63); (20%uint63, 5%uint63); (49%uint63, 31%uint63); (50%uint63, 32%uint63); (51%uint63, 33%uint63); (53%uint63, 34%uint63); (56%uint63, 35%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (3%uint63, 55%uint63); (3%uint63, 57%uint63); (27%uint63, 30%uint63); (3%uint63, 59%uint63); (27%uint63, 30%uint63); (3%uint63, 60%uint63); (27%uint63, 30%uint63); (3%uint63, 61%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (39%uint63, 5%uint63); (40%uint63, 5%uint63); (42%uint63, 5%uint63); (3%uint63, 41%uint63); (44%uint63, 5%uint63); (3%uint63, 43%uint63); (24%uint63, 30%uint63); (46%uint63, 5%uint63); (24%uint63, 30%uint63); (47%uint63, 5%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (3%uint63, 45%uint63); (24%uint63, 30%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (6%uint63, 14%uint63); (6%uint63, 15%uint63); (6%uint63, 16%uint63); (6%uint63, 16%uint63); (7%uint63, 3%uint63); (11%uint63, 3%uint63); (12%uint63, 3%uint63); (13%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (6%uint63, 57%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (6%uint63, 51%uint63); (6%uint63, 52%uint63); (6%uint63, 53%uint63); (6%uint63, 54%uint63); (6%uint63, 55%uint63); (6%uint63, 56%uint63); (6%uint63, 56%uint63); (6%uint63, 16%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (43%uint63, 3%uint63); (44%uint63, 3%uint63); (45%uint63, 3%uint63); (46%uint63, 3%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 25%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 27%uint63); (12%uint63, 30%uint63); (3%uint63, 13%uint63); (16%uint63, 30%uint63); (17%uint63, 30%uint63); (18%uint63, 30%uint63); (4%uint63, 13%uint63); (5%uint63, 13%uint63); (6%uint63, 13%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (7%uint63, 13%uint63); (8%uint63, 13%uint63); (9%uint63, 13%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (10%uint63, 13%uint63); (10%uint63, 13%uint63); (51%uint63, 31%uint63); (52%uint63, 32%uint63); (54%uint63, 33%uint63); (55%uint63, 34%uint63); (57%uint63, 35%uint63); (60%uint63, 36%uint63); (60%uint63, 37%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (2%uint63, 53%uint63); (2%uint63, 56%uint63); (2%uint63, 62%uint63); (2%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 27%uint63); (2%uint63, 62%uint63); (2%uint63, 21%uint63); (2%uint63, 21%uint63); (39%uint63, 13%uint63); (40%uint63, 13%uint63); (58%uint63, 30%uint63); (41%uint63, 13%uint63); (43%uint63, 13%uint63); (59%uint63, 30%uint63); (45%uint63, 13%uint63); (42%uint63, 13%uint63); (44%uint63, 13%uint63); (46%uint63, 13%uint63); (47%uint63, 13%uint63); (59%uint63, 30%uint63); (47%uint63, 13%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (21%uint63, 31%uint63); (22%uint63, 35%uint63); (23%uint63, 36%uint63); (24%uint63, 37%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (25%uint63, 52%uint63); (6%uint63, 8%uint63); (26%uint63, 56%uint63); (27%uint63, 57%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (6%uint63, 17%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (28%uint63, 57%uint63); (29%uint63, 57%uint63); (29%uint63, 57%uint63); (6%uint63, 19%uint63); (7%uint63, 3%uint63); (9%uint63, 3%uint63); (12%uint63, 3%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (43%uint63, 37%uint63); (42%uint63, 31%uint63); (49%uint63, 37%uint63); (50%uint63, 37%uint63); (51%uint63, 37%uint63); (45%uint63, 31%uint63); (46%uint63, 31%uint63); (47%uint63, 31%uint63); (6%uint63, 30%uint63); (6%uint63, 32%uint63); (6%uint63, 33%uint63); (6%uint63, 34%uint63); (38%uint63, 3%uint63); (58%uint63, 3%uint63); (51%uint63, 37%uint63); (39%uint63, 3%uint63); (40%uint63, 3%uint63); (41%uint63, 3%uint63); (51%uint63, 37%uint63); (59%uint63, 3%uint63); (60%uint63, 3%uint63); (61%uint63, 3%uint63); (47%uint63, 31%uint63); (27%uint63, 57%uint63); (27%uint63, 57%uint63); (27%uint63, 57%uint63); (47%uint63, 31%uint63); (47%uint63, 31%uint63); (6%uint63, 53%uint63); (6%uint63, 54%uint63); (6%uint63, 55%uint63); (6%uint63, 55%uint63); (6%uint63, 44%uint63); (6%uint63, 48%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (9%uint63, 11%uint63); (4%uint63, 6%uint63); (8%uint63, 7%uint63); (25%uint63, 15%uint63); (32%uint63, 17%uint63); (37%uint63, 27%uint63); (13%uint63, 10%uint63); (12%uint63, 45%uint63); (55%uint63, 33%uint63); (14%uint63, 11%uint63); (18%uint63, 42%uint63); (30%uint63, 19%uint63); (16%uint63, 45%uint63); (20%uint63, 11%uint63); (24%uint63, 47%uint63); (21%uint63, 11%uint63); (23%uint63, 43%uint63); (55%uint63, 49%uint63); (22%uint63, 45%uint63); (26%uint63, 45%uint63); (31%uint63, 52%uint63); (36%uint63, 41%uint63); (34%uint63, 60%uint63); (12%uint63, 45%uint63); (40%uint63, 56%uint63); (29%uint63, 11%uint63); (44%uint63, 56%uint63); (28%uint63, 45%uint63); (63%uint63, 48%uint63); (54%uint63, 60%uint63); (12%uint63, 45%uint63); (38%uint63, 11%uint63); (53%uint63, 50%uint63); (55%uint63, 49%uint63); (30%uint63, 35%uint63); (12%uint63, 45%uint63); (39%uint63, 45%uint63); (51%uint63, 56%uint63); (54%uint63, 60%uint63); (55%uint63, 33%uint63); (32%uint63, 57%uint63); (37%uint63, 27%uint63); (54%uint63, 60%uint63); (25%uint63, 15%uint63); (55%uint63, 49%uint63); (32%uint63, 58%uint63); (55%uint63, 49%uint63); (61%uint63, 11%uint63); (55%uint63, 33%uint63); (54%uint63, 60%uint63); (32%uint63, 59%uint63); (30%uint63, 46%uint63); (53%uint63, 62%uint63); (12%uint63, 45%uint63); (32%uint63, 59%uint63); (21%uint63, 11%uint63); (21%uint63, 11%uint63); (21%uint63, 11%uint63); (37%uint63, 27%uint63); (39%uint63, 45%uint63); (55%uint63, 33%uint63); (63%uint63, 48%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (9%uint63, 30%uint63); (3%uint63, 5%uint63); (3%uint63, 7%uint63); (32%uint63, 6%uint63); (11%uint63, 35%uint63); (34%uint63, 8%uint63); (13%uint63, 36%uint63); (3%uint63, 10%uint63); (46%uint63, 12%uint63); (3%uint63, 14%uint63); (18%uint63, 50%uint63); (3%uint63, 16%uint63); (53%uint63, 15%uint63); (20%uint63, 54%uint63); (62%uint63, 17%uint63); (21%uint63, 54%uint63); (3%uint63, 19%uint63); (62%uint63, 22%uint63); (3%uint63, 23%uint63); (3%uint63, 24%uint63); (28%uint63, 54%uint63); (62%uint63, 25%uint63); (62%uint63, 26%uint63); (29%uint63, 54%uint63); (29%uint63, 54%uint63); (62%uint63, 26%uint63); (3%uint63, 27%uint63); (3%uint63, 27%uint63); (9%uint63, 56%uint63); (40%uint63, 36%uint63); (3%uint63, 37%uint63); (42%uint63, 36%uint63); (3%uint63, 38%uint63); (9%uint63, 58%uint63); (9%uint63, 61%uint63); (34%uint63, 31%uint63); (34%uint63, 33%uint63); (49%uint63, 54%uint63); (3%uint63, 43%uint63); (51%uint63, 54%uint63); (3%uint63, 44%uint63); (62%uint63, 39%uint63); (62%uint63, 41%uint63); (57%uint63, 36%uint63); (3%uint63, 52%uint63); (57%uint63, 36%uint63); (51%uint63, 54%uint63); (3%uint63, 24%uint63); (9%uint63, 61%uint63); (3%uint63, 24%uint63); (34%uint63, 45%uint63); (3%uint63, 55%uint63); (9%uint63, 61%uint63); (34%uint63, 47%uint63); (9%uint63, 56%uint63); (3%uint63, 59%uint63); (9%uint63, 56%uint63); (62%uint63, 48%uint63); (57%uint63, 36%uint63); (9%uint63, 56%uint63); (3%uint63, 63%uint63); (34%uint63, 60%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (9%uint63, 30%uint63); (56%uint63, 5%uint63); (63%uint63, 7%uint63); (33%uint63, 6%uint63); (11%uint63, 37%uint63); (35%uint63, 8%uint63); (12%uint63, 38%uint63); (63%uint63, 10%uint63); (46%uint63, 13%uint63); (63%uint63, 14%uint63); (63%uint63, 15%uint63); (18%uint63, 53%uint63); (50%uint63, 16%uint63); (59%uint63, 17%uint63); (19%uint63, 55%uint63); (20%uint63, 55%uint63); (63%uint63, 21%uint63); (63%uint63, 23%uint63); (63%uint63, 24%uint63); (59%uint63, 22%uint63); (27%uint63, 55%uint63); (59%uint63, 25%uint63); (59%uint63, 26%uint63); (28%uint63, 55%uint63); (28%uint63, 55%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (59%uint63, 26%uint63); (9%uint63, 30%uint63); (41%uint63, 38%uint63); (42%uint63, 38%uint63); (63%uint63, 34%uint63); (35%uint63, 31%uint63); (63%uint63, 36%uint63); (35%uint63, 32%uint63); (9%uint63, 30%uint63); (9%uint63, 30%uint63); (59%uint63, 43%uint63); (59%uint63, 44%uint63); (63%uint63, 39%uint63); (63%uint63, 40%uint63); (51%uint63, 55%uint63); (52%uint63, 55%uint63); (42%uint63, 38%uint63); (63%uint63, 49%uint63); (59%uint63, 62%uint63); (42%uint63, 38%uint63); (35%uint63, 45%uint63); (63%uint63, 58%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (9%uint63, 30%uint63); (59%uint63, 62%uint63); (9%uint63, 30%uint63); (56%uint63, 5%uint63); (42%uint63, 38%uint63); (35%uint63, 48%uint63); (63%uint63, 58%uint63); (42%uint63, 38%uint63); (42%uint63, 38%uint63); (52%uint63, 55%uint63); (56%uint63, 5%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 8%uint63); (34%uint63, 4%uint63); (36%uint63, 5%uint63); (23%uint63, 10%uint63); (25%uint63, 11%uint63); (50%uint63, 12%uint63); (52%uint63, 13%uint63); (6%uint63, 8%uint63); (54%uint63, 14%uint63); (7%uint63, 8%uint63); (9%uint63, 8%uint63); (43%uint63, 18%uint63); (45%uint63, 19%uint63); (47%uint63, 20%uint63); (54%uint63, 21%uint63); (54%uint63, 22%uint63); (54%uint63, 24%uint63); (15%uint63, 8%uint63); (16%uint63, 8%uint63); (17%uint63, 8%uint63); (47%uint63, 30%uint63); (47%uint63, 31%uint63); (36%uint63, 28%uint63); (47%uint63, 32%uint63); (36%uint63, 29%uint63); (54%uint63, 38%uint63); (54%uint63, 38%uint63); (51%uint63, 37%uint63); (53%uint63, 39%uint63); (26%uint63, 8%uint63); (27%uint63, 8%uint63); (27%uint63, 8%uint63); (54%uint63, 48%uint63); (34%uint63, 4%uint63); (54%uint63, 49%uint63); (34%uint63, 4%uint63); (33%uint63, 8%uint63); (47%uint63, 32%uint63); (35%uint63, 8%uint63); (55%uint63, 63%uint63); (54%uint63, 61%uint63); (57%uint63, 63%uint63); (36%uint63, 40%uint63); (54%uint63, 61%uint63); (36%uint63, 42%uint63); (58%uint63, 63%uint63); (36%uint63, 46%uint63); (47%uint63, 20%uint63); (47%uint63, 20%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (34%uint63, 4%uint63); (36%uint63, 29%uint63); (60%uint63, 63%uint63); (36%uint63, 29%uint63); (36%uint63, 29%uint63); (60%uint63, 63%uint63); (36%uint63, 29%uint63); (47%uint63, 32%uint63); (54%uint63, 49%uint63); (35%uint63, 8%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (21%uint63, 2%uint63); (22%uint63, 2%uint63); (23%uint63, 2%uint63); (24%uint63, 2%uint63); (25%uint63, 2%uint63); (26%uint63, 2%uint63); (27%uint63, 2%uint63); (28%uint63, 2%uint63); (29%uint63, 2%uint63); (29%uint63, 2%uint63); (39%uint63, 3%uint63); (40%uint63, 4%uint63); (41%uint63, 5%uint63); (42%uint63, 6%uint63); (43%uint63, 7%uint63); (44%uint63, 8%uint63); (45%uint63, 9%uint63); (46%uint63, 10%uint63); (46%uint63, 10%uint63); (20%uint63, 11%uint63); (20%uint63, 12%uint63); (20%uint63, 13%uint63); (20%uint63, 14%uint63); (20%uint63, 15%uint63); (20%uint63, 16%uint63); (20%uint63, 17%uint63); (20%uint63, 18%uint63); (20%uint63, 19%uint63); (20%uint63, 19%uint63); (27%uint63, 2%uint63); (27%uint63, 2%uint63); (27%uint63, 2%uint63); (59%uint63, 2%uint63); (60%uint63, 2%uint63); (61%uint63, 2%uint63); (62%uint63, 2%uint63); (63%uint63, 2%uint63); (63%uint63, 2%uint63); (20%uint63, 48%uint63); (20%uint63, 50%uint63); (20%uint63, 52%uint63); (20%uint63, 54%uint63); (20%uint63, 56%uint63); (20%uint63, 57%uint63); (20%uint63, 58%uint63); (20%uint63, 58%uint63); (46%uint63, 10%uint63); (40%uint63, 33%uint63); (43%uint63, 30%uint63); (40%uint63, 34%uint63); (43%uint63, 31%uint63); (40%uint63, 35%uint63); (43%uint63, 32%uint63); (40%uint63, 36%uint63); (43%uint63, 32%uint63); (40%uint63, 37%uint63); (40%uint63, 38%uint63); (40%uint63, 38%uint63); (20%uint63, 49%uint63); (20%uint63, 51%uint63); (20%uint63, 53%uint63); (20%uint63, 55%uint63); (20%uint63, 55%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 24%uint63); (23%uint63, 6%uint63); (5%uint63, 39%uint63); (28%uint63, 7%uint63); (8%uint63, 46%uint63); (9%uint63, 49%uint63); (32%uint63, 10%uint63); (33%uint63, 11%uint63); (12%uint63, 61%uint63); (13%uint63, 62%uint63); (63%uint63, 14%uint63); (63%uint63, 15%uint63); (16%uint63, 62%uint63); (17%uint63, 62%uint63); (63%uint63, 18%uint63); (63%uint63, 19%uint63); (20%uint63, 62%uint63); (20%uint63, 62%uint63); (63%uint63, 19%uint63); (58%uint63, 22%uint63); (25%uint63, 39%uint63); (58%uint63, 27%uint63); (40%uint63, 43%uint63); (28%uint63, 29%uint63); (51%uint63, 35%uint63); (31%uint63, 39%uint63); (58%uint63, 30%uint63); (26%uint63, 49%uint63); (45%uint63, 39%uint63); (28%uint63, 41%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (51%uint63, 44%uint63); (38%uint63, 62%uint63); (47%uint63, 39%uint63); (48%uint63, 39%uint63); (63%uint63, 50%uint63); (60%uint63, 43%uint63); (23%uint63, 6%uint63); (34%uint63, 49%uint63); (63%uint63, 54%uint63); (40%uint63, 43%uint63); (42%uint63, 62%uint63); (28%uint63, 59%uint63); (60%uint63, 43%uint63); (28%uint63, 59%uint63); (28%uint63, 59%uint63); (60%uint63, 43%uint63); (17%uint63, 62%uint63); (58%uint63, 55%uint63); (63%uint63, 54%uint63); (51%uint63, 44%uint63); (17%uint63, 62%uint63); (48%uint63, 39%uint63); (51%uint63, 44%uint63); (51%uint63, 44%uint63); (58%uint63, 22%uint63); (53%uint63, 49%uint63); (23%uint63, 6%uint63); (60%uint63, 43%uint63); (60%uint63, 43%uint63); (58%uint63, 37%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 38%uint63); (6%uint63, 49%uint63); (8%uint63, 30%uint63); (42%uint63, 7%uint63); (10%uint63, 31%uint63); (11%uint63, 62%uint63); (42%uint63, 9%uint63); (13%uint63, 62%uint63); (42%uint63, 12%uint63); (15%uint63, 34%uint63); (14%uint63, 62%uint63); (17%uint63, 35%uint63); (19%uint63, 41%uint63); (42%uint63, 16%uint63); (18%uint63, 62%uint63); (42%uint63, 20%uint63); (22%uint63, 41%uint63); (42%uint63, 23%uint63); (21%uint63, 62%uint63); (26%uint63, 41%uint63); (42%uint63, 25%uint63); (24%uint63, 62%uint63); (28%uint63, 41%uint63); (27%uint63, 62%uint63); (42%uint63, 29%uint63); (28%uint63, 41%uint63); (42%uint63, 29%uint63); (27%uint63, 62%uint63); (32%uint63, 49%uint63); (33%uint63, 49%uint63); (45%uint63, 31%uint63); (46%uint63, 31%uint63); (36%uint63, 49%uint63); (37%uint63, 49%uint63); (61%uint63, 31%uint63); (63%uint63, 31%uint63); (39%uint63, 38%uint63); (40%uint63, 30%uint63); (42%uint63, 51%uint63); (44%uint63, 49%uint63); (42%uint63, 7%uint63); (52%uint63, 62%uint63); (63%uint63, 31%uint63); (42%uint63, 43%uint63); (42%uint63, 47%uint63); (53%uint63, 62%uint63); (50%uint63, 30%uint63); (48%uint63, 38%uint63); (42%uint63, 54%uint63); (13%uint63, 62%uint63); (19%uint63, 60%uint63); (19%uint63, 60%uint63); (13%uint63, 62%uint63); (42%uint63, 54%uint63); (55%uint63, 30%uint63); (18%uint63, 62%uint63); (53%uint63, 62%uint63); (53%uint63, 62%uint63); (44%uint63, 49%uint63); (42%uint63, 58%uint63); (56%uint63, 38%uint63); (42%uint63, 59%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 32%uint63); (7%uint63, 33%uint63); (8%uint63, 30%uint63); (44%uint63, 6%uint63); (12%uint63, 43%uint63); (10%uint63, 31%uint63); (44%uint63, 9%uint63); (13%uint63, 52%uint63); (44%uint63, 11%uint63); (15%uint63, 55%uint63); (14%uint63, 36%uint63); (17%uint63, 37%uint63); (44%uint63, 16%uint63); (20%uint63, 38%uint63); (18%uint63, 55%uint63); (44%uint63, 19%uint63); (22%uint63, 38%uint63); (23%uint63, 55%uint63); (44%uint63, 21%uint63); (25%uint63, 55%uint63); (44%uint63, 24%uint63); (26%uint63, 38%uint63); (28%uint63, 55%uint63); (27%uint63, 38%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (27%uint63, 38%uint63); (28%uint63, 55%uint63); (34%uint63, 33%uint63); (35%uint63, 33%uint63); (40%uint63, 32%uint63); (48%uint63, 32%uint63); (47%uint63, 63%uint63); (49%uint63, 63%uint63); (41%uint63, 33%uint63); (42%uint63, 33%uint63); (51%uint63, 33%uint63); (44%uint63, 53%uint63); (39%uint63, 30%uint63); (49%uint63, 63%uint63); (49%uint63, 63%uint63); (60%uint63, 32%uint63); (44%uint63, 6%uint63); (56%uint63, 55%uint63); (58%uint63, 55%uint63); (44%uint63, 45%uint63); (50%uint63, 30%uint63); (44%uint63, 46%uint63); (44%uint63, 54%uint63); (49%uint63, 63%uint63); (60%uint63, 32%uint63); (13%uint63, 52%uint63); (13%uint63, 52%uint63); (60%uint63, 32%uint63); (20%uint63, 38%uint63); (44%uint63, 54%uint63); (20%uint63, 38%uint63); (18%uint63, 55%uint63); (57%uint63, 30%uint63); (58%uint63, 55%uint63); (58%uint63, 55%uint63); (35%uint63, 33%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 4%uint63); (5%uint63, 43%uint63); (34%uint63, 8%uint63); (7%uint63, 51%uint63); (6%uint63, 30%uint63); (44%uint63, 10%uint63); (9%uint63, 31%uint63); (11%uint63, 60%uint63); (50%uint63, 12%uint63); (13%uint63, 60%uint63); (14%uint63, 38%uint63); (15%uint63, 60%uint63); (16%uint63, 39%uint63); (59%uint63, 17%uint63); (18%uint63, 45%uint63); (59%uint63, 20%uint63); (19%uint63, 60%uint63); (59%uint63, 23%uint63); (21%uint63, 45%uint63); (22%uint63, 60%uint63); (59%uint63, 24%uint63); (26%uint63, 45%uint63); (25%uint63, 60%uint63); (27%uint63, 60%uint63); (28%uint63, 45%uint63); (59%uint63, 29%uint63); (28%uint63, 45%uint63); (59%uint63, 29%uint63); (27%uint63, 60%uint63); (32%uint63, 51%uint63); (33%uint63, 51%uint63); (35%uint63, 63%uint63); (37%uint63, 63%uint63); (34%uint63, 8%uint63); (50%uint63, 47%uint63); (44%uint63, 58%uint63); (50%uint63, 49%uint63); (40%uint63, 51%uint63); (41%uint63, 51%uint63); (54%uint63, 63%uint63); (55%uint63, 63%uint63); (44%uint63, 62%uint63); (46%uint63, 43%uint63); (34%uint63, 8%uint63); (48%uint63, 51%uint63); (36%uint63, 30%uint63); (53%uint63, 60%uint63); (61%uint63, 63%uint63); (56%uint63, 60%uint63); (34%uint63, 8%uint63); (52%uint63, 43%uint63); (42%uint63, 30%uint63); (18%uint63, 45%uint63); (50%uint63, 49%uint63); (50%uint63, 49%uint63); (18%uint63, 45%uint63); (44%uint63, 62%uint63); (13%uint63, 60%uint63); (34%uint63, 8%uint63); (52%uint63, 43%uint63); (50%uint63, 49%uint63); (13%uint63, 60%uint63); (33%uint63, 51%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_072_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0LD_1RE1LG_0RF0RD_1RC0RB_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0RD_1LE1RG_0LF0LD_1LC0LB_0RD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_01 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1RC_1LE0RG_0LG0LA_1LG1LF_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC---_1LD1LC_1RE0LG_0RG0RA_1RG1RF_0LA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_1LB0RE_0RA1RE_---0RG_1LB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_1RB0LE_0LA1LE_---0LG_1RB1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_03 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RG1RD_---1RE_0LF0RA_1LB1LF_0LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RB_1LG1LD_---1LE_0RF0LA_1RB1RF_0RG1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_04 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RG1RD_---1RE_0LF0RA_1LB1LF_0RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RB_1LG1LD_---1LE_0RF0LA_1RB1RF_0LB1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_05 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RG1RD_---1RE_0LF0RA_1LB1LF_1RG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RB_1LG1LD_---1LE_0RF0LA_1RB1RF_1LG1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD0RD_1RE1LB_0RA0RE_---0RG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD0LD_1LE1RB_0LA0LE_---0LG_0RC1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD0RD_1RE1LB_0RA0RE_---0RG_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD0LD_1LE1RB_0LA0LE_---0LG_0RC1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_08 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RA0LD_1RE0LE_1RC1LB_0RE1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_0LA0RD_1LE0RE_1LC1RB_0LE1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_09 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_0RA0RE_0RG1RC_0LG0RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_0LA0LE_0LG1LC_0RG0LA_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_10 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_0RA1RE_1RG1RC_0LB0LG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_0LA1LE_1LG1LC_0RB0RG_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_11 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_1LA0RE_0RG1RC_0LG0RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_1RA0LE_0LG1LC_0RG0LA_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_12 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_0LF1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_0RF1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_13 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA0LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_14 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA0LG_0RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_15 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA0LG_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_16 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA0LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_17 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA0LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_18 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_19 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_20 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_21 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_22 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_23 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_24 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0LC0LE_0RA0RC_1RA1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0RC0RE_0LA0LC_1LA1LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_25 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RG1LD_1LE1LC_1LF0LD_1RG0RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RD_0LG1RD_1RE1RC_1RF0RD_1LG0LC_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_26 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LD_1LE1LC_1RA0RE_1RG1LF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RD_1RE1RC_1LA0LE_1LG1RF_---0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_27 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LD_1LE1LA_0LB0RA_1RE1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RD_1RE1RA_0RB0LA_1LE1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_28 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC0RE_1LB0RA_1RG0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RE_1LE1RD_0RC0LE_1RB0LA_1LG0LB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_29 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RF0LD_1LE1LA_0LB0RA_1RE1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RE_1LF0RD_1RE1RA_0RB0LA_1LE1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_30 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_1LE0RD_0LB0RA_0RE0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0RD_1RE0LD_0RB0LA_0LE0LG_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_31 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_1LE0RD_0LB0RA_0RE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0RD_1RE0LD_0RB0LA_0LE1LG_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_32 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0RD_1RC1LE_0LD0LC_1RA0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0LD_1LC1RE_0RD0RC_1LA0LG_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_33 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RC_1LE0LB_1RA0LD_1RD---_1LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LC_1RE0RB_1LA0RD_1LD---_1RB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_34 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LB_0RE0LC_---1RA_0RD0LA_1RA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RB_0LE0RC_---1LA_0LD0RA_1LA0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_35 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LB_0RE0LC_1RA0LD_---0RD_1RA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RB_0LE0RC_1LA0RD_---0LD_1LA0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_36 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_1RA---_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_1LA---_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_37 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RA0RD_1RC1LE_0LD0LC_1RA---_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LA0LD_1LC1RE_0RD0RC_1LA---_0RB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_38 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE0RA_1RA0LG_1RC---_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE0LA_1LA0RG_1LC---_0RC0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_39 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_1RE0LE_0LA0RG_0RE---_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RB_1LE0RE_0RA0LG_0LE---_1LE0RC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_40 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RD0RE_1LF0LC_0LB0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_1LD0LE_1RF0RC_0RB0LG_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_41 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RD0RE_1LF0LC_0LB0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_1LD0LE_1RF0RC_0RB0LG_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_42 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RD0RE_1LF0RC_0LB1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_1LD0LE_1RF0LC_0RB1LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_43 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RD0RE_1LF1LG_0LB0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_1LD0LE_1RF1RG_0RB0LG_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_44 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD1LB_1LE0LC_0RB1RE_0RG1RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD1RB_1RE0RC_0LB1LE_0LG1LE_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_45 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC1LB_1RF1RG_0RG---_1RG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC1RB_1LF1LG_0LG---_1LG0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_46 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE0LA_---1RF_0LD1RG_1RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE0RA_---1LF_0RD1LG_1LC0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_47 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE0LA_0RG1RF_0LD0RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE0RA_0LG1LF_0RD0LF_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_48 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE0LA_1RG1RF_0LD0RF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE0RA_1LG1LF_0RD0LF_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_49 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE0LG_---1RA_0RE0RC_1LD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE0RG_---1LA_0LE0LC_1RD0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_50 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_1RE0LB_0RG0RF_1LD0LD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_1LE0RB_0LG0LF_1RD0RD_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_51 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_1RE0LB_1RG0RF_1LD0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_1LE0RB_1LG0LF_1RD0RD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_52 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0RD_0LE1LD_1LF1LB_1RG0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0LD_0RE1RD_1RF1RB_1LG0RC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_53 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1RD_0LE0RC_1LF1LE_1RG0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1LD_0RE0LC_1RF1RE_1LG0RB_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_54 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE1LD_1RC1LE_1LF0LB_0RG0LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE1RD_1LC1RE_1RF0RB_0LG0RD_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_55 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LE0LD_1RA0RA_1LD0LC_---1RG_0LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LB_1RE0RD_1LA0LA_1RD0RC_---1LG_0RB0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_56 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LE0LD_1RA0RA_1LD0LC_---1RG_0LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LB_1RE0RD_1LA0LA_1RD0RC_---1LG_0RE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_57 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE---_1LA0RA_1RD0LG_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE---_1RA0LA_1LD0RG_0RE1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_58 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1LD_1LA0RA_0RG0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE1RD_1RA0LA_0LG0RD_0RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_59 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1LD_1LA0RA_0RG0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE1RD_1RA0LA_0LG0RD_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_60 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1LD_1LA0RA_1RG0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE1RD_1RA0LA_1LG0RD_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_61 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1LD_1LA0RG_0RG0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE1RD_1RA0LG_0LG0RD_0RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_62 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_0LE1LD_1LA0RG_0RG0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_0RE1RD_1RA0LG_0LG0RD_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_63 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RG1LD_0LE1LD_1RF1LB_0RA1RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LG1RD_0RE1RD_1LF1RB_0LA1LA_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_64 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LF_---0RA_1RA1LG_1LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RF_---0LA_1LA1RG_1RB0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_65 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1LC0RA_1RE1LB_1RG1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RE0RD_1RC0LA_1LE1RB_1LG1RC_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_66 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA1LC_1LA0LB_1RC0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RE0RD_1LA1RC_1RA0RB_1LC0LG_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_67 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_0LD---_0LG0LF_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA0LE_0RD---_0RG0RF_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_68 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_0RA---_0LG0LF_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA0LE_0LA---_0RG0RF_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_69 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_1RB---_0LG0LF_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA0LE_1LB---_0RG0RF_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_70 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_1RB0RG_0LE0LF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA0LE_1LB0LG_0RE0RF_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_71 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA1RE_0LB---_0LG0LF_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA1LE_0RB---_0RG0RF_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_72 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA1RE_0LB0RG_1LE0LF_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA1LE_0RB0LG_1RE0RF_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_072_73 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RE0LD_1RF1RB_1RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LE0RD_1LF1LB_1LG0RE_---1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_74 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RE0LD_1RF1RB_1RG1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LE0RD_1LF1LB_1LG1RC_---1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_072_75 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RF1LE_0RA1RB_1RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LF1RE_0LA1LB_1LG0RE_---1LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_76 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RG1LE_0RA1RA_1RE0LG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LG1RE_0LA1LA_1LE0RG_---0RE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_072_77 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RG1LE_0RA1RA_1RE0LG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LG1RE_0LA1LA_1LE0RG_---1LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_78 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RG1LE_0RA1RA_1RE1LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LG1RE_0LA1LA_1LE1RC_---1LB") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_79 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LB_0RE0RF_---1RB_0LG1LF_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD1RB_0LE0LF_---1LB_0RG1RF_1RA1RC") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_80 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1RE0LF_1RA0LF_1RG0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE0RD_1LE0RF_1LA0RF_1LG0RB_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_81 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC1LD_1LA1LB_0RG1RD_---0RD_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC1RD_1RA1RB_0LG1LD_---0LD_0LB1LA") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_82 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1RA0LC_---1RD_0RG1LD_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1LA0RC_---1LD_0LG1RD_0LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_83 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1RE1LC_0RA0LE_0RG1RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1LE1RC_0LA0RE_0LG1LD_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_84 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0LE0LB_1RA0LF_0RD0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RF0RD_0RE0RB_1LA0RF_0LD0LG_0RB---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_85 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_0LE0LB_1RA0LF_0RD0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RF0RD_0RE0RB_1LA0RF_0LD0LG_1RF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_86 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RA0LC_1RA1RE_0RA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LA0RC_1LA1LE_0LA1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_072_87 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RA0LC_1RA1RE_0RD1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LA0RC_1LA1LE_0LD1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_88 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA1LD_0LB0LD_1RA1RD_---1RG_1RD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA1RD_0RB0RD_1LA1LD_---1LG_1LD1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_89 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LB_1RE1LB_0LD1RA_0RG0RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RB_1LE1RB_0RD1LA_0LG0LA_---1LB") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_90 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1LB_1RB0LB_1RG1RA_1RC1LB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1RB_1LB0RB_1LG1LA_1LC1RB_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_91 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA0LD_1LA0LB_1RA0RC_0RG0LC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA0RD_1RA0RB_1LA0LC_0LG0RC_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_072_92 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LE0LB_0LF0RC_1RE0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RE0RB_0RF0LC_1LE0LG_1LA---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_072_93 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RG0LD_1LE0LB_1RA0LC_0RC---_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LG0RD_1RE0RB_1LA0RC_0LC---_0LG1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_94 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LB_1RE1LB_1RF---_0RA1RG_0RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RB_1LE1RB_1LF---_0LA1LG_0LC0LE") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_95 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD1LB_1RE0LG_0RA1LB_---1RD_0LE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD1RB_1LE0RG_0LA1RB_---1LD_0RE1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_072_96 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD1LB_1RE0LG_0RA1LB_---1RD_0LE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD1RB_1LE0RG_0LA1RB_---1LD_0RE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_97 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB0RD_1LA0LE_0RA0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB0LD_1RA0RE_0LA0LG_0RC---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_98 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB0RD_1LA0LE_0RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB0LD_1RA0RE_0LA1LG_0RE---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_072_99 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB0RD_1LA0RG_0RA0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB0LD_1RA0LG_0LA0LG_0RC---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
