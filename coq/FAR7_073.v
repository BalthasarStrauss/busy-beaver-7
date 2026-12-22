(* FAR7_073.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 73/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 36%uint63); (5%uint63, 41%uint63); (8%uint63, 30%uint63); (11%uint63, 31%uint63); (57%uint63, 7%uint63); (10%uint63, 53%uint63); (57%uint63, 9%uint63); (13%uint63, 53%uint63); (16%uint63, 34%uint63); (57%uint63, 12%uint63); (14%uint63, 53%uint63); (18%uint63, 35%uint63); (20%uint63, 40%uint63); (17%uint63, 53%uint63); (57%uint63, 15%uint63); (24%uint63, 40%uint63); (57%uint63, 19%uint63); (21%uint63, 53%uint63); (57%uint63, 22%uint63); (27%uint63, 40%uint63); (23%uint63, 53%uint63); (28%uint63, 40%uint63); (57%uint63, 25%uint63); (26%uint63, 53%uint63); (28%uint63, 40%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (26%uint63, 53%uint63); (32%uint63, 41%uint63); (33%uint63, 41%uint63); (42%uint63, 62%uint63); (44%uint63, 63%uint63); (37%uint63, 41%uint63); (38%uint63, 41%uint63); (39%uint63, 36%uint63); (55%uint63, 63%uint63); (56%uint63, 63%uint63); (43%uint63, 30%uint63); (45%uint63, 41%uint63); (46%uint63, 36%uint63); (57%uint63, 47%uint63); (57%uint63, 52%uint63); (57%uint63, 49%uint63); (56%uint63, 63%uint63); (48%uint63, 30%uint63); (50%uint63, 53%uint63); (57%uint63, 58%uint63); (51%uint63, 53%uint63); (20%uint63, 40%uint63); (20%uint63, 40%uint63); (13%uint63, 53%uint63); (61%uint63, 36%uint63); (17%uint63, 53%uint63); (57%uint63, 49%uint63); (57%uint63, 49%uint63); (57%uint63, 59%uint63); (13%uint63, 53%uint63); (10%uint63, 53%uint63); (57%uint63, 58%uint63); (60%uint63, 30%uint63); (33%uint63, 41%uint63); (33%uint63, 41%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 32%uint63); (7%uint63, 33%uint63); (8%uint63, 30%uint63); (59%uint63, 6%uint63); (11%uint63, 38%uint63); (12%uint63, 31%uint63); (59%uint63, 9%uint63); (13%uint63, 47%uint63); (14%uint63, 52%uint63); (16%uint63, 36%uint63); (59%uint63, 10%uint63); (17%uint63, 37%uint63); (20%uint63, 39%uint63); (18%uint63, 52%uint63); (59%uint63, 15%uint63); (59%uint63, 19%uint63); (24%uint63, 39%uint63); (22%uint63, 52%uint63); (59%uint63, 21%uint63); (25%uint63, 52%uint63); (27%uint63, 39%uint63); (26%uint63, 52%uint63); (59%uint63, 23%uint63); (29%uint63, 39%uint63); (29%uint63, 39%uint63); (59%uint63, 28%uint63); (26%uint63, 52%uint63); (59%uint63, 28%uint63); (34%uint63, 33%uint63); (35%uint63, 33%uint63); (40%uint63, 32%uint63); (46%uint63, 32%uint63); (44%uint63, 55%uint63); (45%uint63, 57%uint63); (42%uint63, 33%uint63); (43%uint63, 33%uint63); (46%uint63, 32%uint63); (51%uint63, 33%uint63); (41%uint63, 30%uint63); (59%uint63, 53%uint63); (45%uint63, 63%uint63); (45%uint63, 63%uint63); (59%uint63, 48%uint63); (59%uint63, 50%uint63); (49%uint63, 30%uint63); (46%uint63, 32%uint63); (54%uint63, 52%uint63); (59%uint63, 60%uint63); (56%uint63, 52%uint63); (45%uint63, 63%uint63); (46%uint63, 32%uint63); (13%uint63, 47%uint63); (20%uint63, 39%uint63); (35%uint63, 33%uint63); (20%uint63, 39%uint63); (35%uint63, 33%uint63); (18%uint63, 52%uint63); (59%uint63, 61%uint63); (13%uint63, 47%uint63); (11%uint63, 38%uint63); (59%uint63, 60%uint63); (35%uint63, 33%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 39%uint63); (6%uint63, 44%uint63); (7%uint63, 30%uint63); (37%uint63, 8%uint63); (10%uint63, 31%uint63); (53%uint63, 9%uint63); (11%uint63, 58%uint63); (12%uint63, 58%uint63); (55%uint63, 13%uint63); (15%uint63, 34%uint63); (17%uint63, 35%uint63); (14%uint63, 58%uint63); (19%uint63, 41%uint63); (55%uint63, 16%uint63); (18%uint63, 58%uint63); (55%uint63, 20%uint63); (22%uint63, 41%uint63); (55%uint63, 23%uint63); (21%uint63, 58%uint63); (27%uint63, 41%uint63); (55%uint63, 25%uint63); (24%uint63, 58%uint63); (28%uint63, 41%uint63); (26%uint63, 58%uint63); (28%uint63, 41%uint63); (55%uint63, 29%uint63); (55%uint63, 29%uint63); (26%uint63, 58%uint63); (32%uint63, 44%uint63); (33%uint63, 44%uint63); (36%uint63, 31%uint63); (38%uint63, 31%uint63); (42%uint63, 44%uint63); (43%uint63, 44%uint63); (55%uint63, 45%uint63); (37%uint63, 63%uint63); (55%uint63, 47%uint63); (40%uint63, 39%uint63); (46%uint63, 30%uint63); (50%uint63, 44%uint63); (56%uint63, 31%uint63); (57%uint63, 31%uint63); (48%uint63, 39%uint63); (49%uint63, 58%uint63); (53%uint63, 54%uint63); (51%uint63, 58%uint63); (52%uint63, 30%uint63); (19%uint63, 41%uint63); (61%uint63, 31%uint63); (19%uint63, 41%uint63); (53%uint63, 60%uint63); (37%uint63, 63%uint63); (12%uint63, 58%uint63); (37%uint63, 63%uint63); (55%uint63, 47%uint63); (55%uint63, 47%uint63); (59%uint63, 39%uint63); (62%uint63, 30%uint63); (12%uint63, 58%uint63); (55%uint63, 47%uint63); (53%uint63, 60%uint63); (11%uint63, 58%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (19%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 45%uint63); (55%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (56%uint63, 21%uint63); (2%uint63, 52%uint63); (57%uint63, 21%uint63); (2%uint63, 54%uint63); (58%uint63, 21%uint63); (2%uint63, 54%uint63); (58%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (39%uint63, 22%uint63); (42%uint63, 23%uint63); (43%uint63, 24%uint63); (44%uint63, 25%uint63); (45%uint63, 26%uint63); (46%uint63, 27%uint63); (47%uint63, 28%uint63); (48%uint63, 29%uint63); (48%uint63, 29%uint63); (52%uint63, 21%uint63); (2%uint63, 62%uint63); (54%uint63, 21%uint63); (2%uint63, 62%uint63); (56%uint63, 21%uint63); (2%uint63, 62%uint63); (57%uint63, 21%uint63); (2%uint63, 62%uint63); (58%uint63, 21%uint63); (2%uint63, 30%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 36%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (35%uint63, 21%uint63); (2%uint63, 49%uint63); (37%uint63, 21%uint63); (2%uint63, 50%uint63); (37%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (60%uint63, 21%uint63); (19%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (52%uint63, 26%uint63); (54%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 45%uint63); (60%uint63, 21%uint63); (2%uint63, 45%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 38%uint63); (2%uint63, 32%uint63); (2%uint63, 40%uint63); (2%uint63, 33%uint63); (2%uint63, 41%uint63); (2%uint63, 34%uint63); (2%uint63, 42%uint63); (2%uint63, 35%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (37%uint63, 21%uint63); (2%uint63, 59%uint63); (39%uint63, 21%uint63); (2%uint63, 61%uint63); (39%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (13%uint63, 3%uint63); (58%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (16%uint63, 9%uint63); (18%uint63, 11%uint63); (62%uint63, 23%uint63); (24%uint63, 12%uint63); (21%uint63, 17%uint63); (27%uint63, 14%uint63); (58%uint63, 31%uint63); (4%uint63, 10%uint63); (58%uint63, 34%uint63); (29%uint63, 22%uint63); (4%uint63, 33%uint63); (38%uint63, 20%uint63); (4%uint63, 35%uint63); (32%uint63, 26%uint63); (58%uint63, 44%uint63); (4%uint63, 39%uint63); (50%uint63, 28%uint63); (62%uint63, 37%uint63); (4%uint63, 15%uint63); (43%uint63, 36%uint63); (52%uint63, 30%uint63); (4%uint63, 19%uint63); (58%uint63, 51%uint63); (4%uint63, 45%uint63); (58%uint63, 53%uint63); (62%uint63, 23%uint63); (4%uint63, 47%uint63); (18%uint63, 63%uint63); (62%uint63, 23%uint63); (18%uint63, 63%uint63); (59%uint63, 42%uint63); (62%uint63, 55%uint63); (4%uint63, 25%uint63); (18%uint63, 63%uint63); (56%uint63, 46%uint63); (57%uint63, 48%uint63); (58%uint63, 61%uint63); (4%uint63, 60%uint63); (62%uint63, 23%uint63); (18%uint63, 63%uint63); (59%uint63, 54%uint63); (18%uint63, 63%uint63); (59%uint63, 54%uint63); (57%uint63, 48%uint63); (4%uint63, 40%uint63); (62%uint63, 23%uint63); (4%uint63, 41%uint63); (62%uint63, 23%uint63); (58%uint63, 61%uint63); (62%uint63, 55%uint63); (4%uint63, 60%uint63); (4%uint63, 60%uint63); (4%uint63, 10%uint63); (4%uint63, 49%uint63); (18%uint63, 63%uint63); (62%uint63, 23%uint63); (4%uint63, 10%uint63); (27%uint63, 14%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (18%uint63, 3%uint63); (18%uint63, 9%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (15%uint63, 8%uint63); (17%uint63, 10%uint63); (24%uint63, 12%uint63); (18%uint63, 25%uint63); (27%uint63, 14%uint63); (23%uint63, 13%uint63); (18%uint63, 35%uint63); (39%uint63, 20%uint63); (18%uint63, 36%uint63); (4%uint63, 31%uint63); (30%uint63, 21%uint63); (4%uint63, 33%uint63); (4%uint63, 11%uint63); (34%uint63, 22%uint63); (18%uint63, 48%uint63); (53%uint63, 28%uint63); (57%uint63, 32%uint63); (4%uint63, 37%uint63); (4%uint63, 16%uint63); (18%uint63, 38%uint63); (44%uint63, 29%uint63); (4%uint63, 19%uint63); (18%uint63, 51%uint63); (59%uint63, 40%uint63); (4%uint63, 42%uint63); (17%uint63, 60%uint63); (18%uint63, 58%uint63); (17%uint63, 61%uint63); (4%uint63, 45%uint63); (18%uint63, 25%uint63); (18%uint63, 25%uint63); (17%uint63, 62%uint63); (18%uint63, 50%uint63); (4%uint63, 26%uint63); (18%uint63, 58%uint63); (55%uint63, 46%uint63); (17%uint63, 63%uint63); (56%uint63, 47%uint63); (4%uint63, 52%uint63); (17%uint63, 63%uint63); (59%uint63, 54%uint63); (59%uint63, 54%uint63); (18%uint63, 25%uint63); (56%uint63, 47%uint63); (18%uint63, 50%uint63); (18%uint63, 25%uint63); (17%uint63, 63%uint63); (4%uint63, 41%uint63); (18%uint63, 58%uint63); (4%uint63, 52%uint63); (4%uint63, 52%uint63); (4%uint63, 43%uint63); (18%uint63, 25%uint63); (4%uint63, 49%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 9%uint63); (15%uint63, 4%uint63); (16%uint63, 5%uint63); (6%uint63, 14%uint63); (7%uint63, 24%uint63); (23%uint63, 8%uint63); (25%uint63, 10%uint63); (11%uint63, 30%uint63); (13%uint63, 20%uint63); (12%uint63, 31%uint63); (28%uint63, 17%uint63); (29%uint63, 18%uint63); (16%uint63, 39%uint63); (13%uint63, 26%uint63); (15%uint63, 50%uint63); (15%uint63, 54%uint63); (46%uint63, 59%uint63); (47%uint63, 60%uint63); (62%uint63, 55%uint63); (22%uint63, 20%uint63); (62%uint63, 56%uint63); (16%uint63, 45%uint63); (15%uint63, 54%uint63); (13%uint63, 40%uint63); (15%uint63, 54%uint63); (32%uint63, 20%uint63); (62%uint63, 61%uint63); (15%uint63, 54%uint63); (15%uint63, 54%uint63); (13%uint63, 41%uint63); (13%uint63, 43%uint63); (16%uint63, 49%uint63); (62%uint63, 61%uint63); (19%uint63, 31%uint63); (16%uint63, 51%uint63); (21%uint63, 31%uint63); (16%uint63, 52%uint63); (16%uint63, 53%uint63); (57%uint63, 24%uint63); (35%uint63, 20%uint63); (37%uint63, 20%uint63); (27%uint63, 31%uint63); (38%uint63, 20%uint63); (33%uint63, 31%uint63); (58%uint63, 24%uint63); (29%uint63, 18%uint63); (29%uint63, 18%uint63); (33%uint63, 31%uint63); (58%uint63, 24%uint63); (6%uint63, 14%uint63); (58%uint63, 24%uint63); (58%uint63, 24%uint63); (58%uint63, 24%uint63); (6%uint63, 14%uint63); (47%uint63, 60%uint63); (47%uint63, 60%uint63); (25%uint63, 34%uint63); (25%uint63, 36%uint63); (13%uint63, 43%uint63); (13%uint63, 43%uint63); (47%uint63, 60%uint63); (15%uint63, 54%uint63); (16%uint63, 53%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (43%uint63, 26%uint63); (45%uint63, 27%uint63); (47%uint63, 28%uint63); (49%uint63, 29%uint63); (49%uint63, 29%uint63); (2%uint63, 32%uint63); (2%uint63, 35%uint63); (51%uint63, 21%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 53%uint63); (19%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 54%uint63); (2%uint63, 60%uint63); (2%uint63, 59%uint63); (2%uint63, 62%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 38%uint63); (2%uint63, 63%uint63); (42%uint63, 21%uint63); (30%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (31%uint63, 21%uint63); (50%uint63, 21%uint63); (33%uint63, 21%uint63); (52%uint63, 21%uint63); (34%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (20%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (34%uint63, 25%uint63); (37%uint63, 26%uint63); (39%uint63, 27%uint63); (41%uint63, 28%uint63); (42%uint63, 29%uint63); (42%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (55%uint63, 21%uint63); (2%uint63, 62%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 63%uint63); (58%uint63, 21%uint63); (2%uint63, 63%uint63); (58%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 53%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (18%uint63, 6%uint63); (19%uint63, 7%uint63); (20%uint63, 8%uint63); (21%uint63, 9%uint63); (22%uint63, 10%uint63); (22%uint63, 10%uint63); (11%uint63, 16%uint63); (11%uint63, 17%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (11%uint63, 37%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (11%uint63, 48%uint63); (11%uint63, 48%uint63); (11%uint63, 48%uint63); (11%uint63, 48%uint63); (11%uint63, 48%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (33%uint63, 44%uint63); (34%uint63, 45%uint63); (51%uint63, 38%uint63); (53%uint63, 39%uint63); (40%uint63, 52%uint63); (41%uint63, 54%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (11%uint63, 35%uint63); (11%uint63, 36%uint63); (55%uint63, 45%uint63); (56%uint63, 45%uint63); (61%uint63, 54%uint63); (15%uint63, 46%uint63); (15%uint63, 47%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (13%uint63, 49%uint63); (13%uint63, 50%uint63); (18%uint63, 6%uint63); (18%uint63, 6%uint63); (61%uint63, 54%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (11%uint63, 30%uint63); (13%uint63, 42%uint63); (11%uint63, 30%uint63); (13%uint63, 43%uint63); (11%uint63, 57%uint63); (11%uint63, 58%uint63); (56%uint63, 45%uint63); (56%uint63, 45%uint63); (34%uint63, 45%uint63); (34%uint63, 45%uint63); (11%uint63, 60%uint63); (20%uint63, 8%uint63); (20%uint63, 8%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 4%uint63); (43%uint63, 8%uint63); (44%uint63, 9%uint63); (10%uint63, 50%uint63); (5%uint63, 2%uint63); (5%uint63, 3%uint63); (45%uint63, 11%uint63); (16%uint63, 52%uint63); (17%uint63, 54%uint63); (5%uint63, 7%uint63); (20%uint63, 56%uint63); (45%uint63, 14%uint63); (45%uint63, 15%uint63); (25%uint63, 56%uint63); (26%uint63, 56%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (45%uint63, 19%uint63); (28%uint63, 56%uint63); (5%uint63, 18%uint63); (29%uint63, 56%uint63); (29%uint63, 56%uint63); (45%uint63, 21%uint63); (45%uint63, 22%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (45%uint63, 22%uint63); (5%uint63, 27%uint63); (5%uint63, 27%uint63); (51%uint63, 46%uint63); (53%uint63, 47%uint63); (55%uint63, 48%uint63); (57%uint63, 49%uint63); (59%uint63, 58%uint63); (59%uint63, 58%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (5%uint63, 34%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (5%uint63, 3%uint63); (5%uint63, 3%uint63); (5%uint63, 3%uint63); (20%uint63, 60%uint63); (20%uint63, 61%uint63); (20%uint63, 62%uint63); (20%uint63, 63%uint63); (36%uint63, 50%uint63); (5%uint63, 3%uint63); (37%uint63, 50%uint63); (5%uint63, 3%uint63); (38%uint63, 50%uint63); (5%uint63, 3%uint63); (39%uint63, 50%uint63); (5%uint63, 3%uint63); (20%uint63, 63%uint63); (5%uint63, 3%uint63); (40%uint63, 50%uint63); (41%uint63, 50%uint63); (42%uint63, 50%uint63); (42%uint63, 50%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 39%uint63); (5%uint63, 30%uint63); (8%uint63, 39%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 30%uint63); (13%uint63, 30%uint63); (14%uint63, 30%uint63); (15%uint63, 39%uint63); (16%uint63, 39%uint63); (17%uint63, 39%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 39%uint63); (25%uint63, 39%uint63); (26%uint63, 39%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (26%uint63, 39%uint63); (59%uint63, 31%uint63); (60%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (40%uint63, 30%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (41%uint63, 30%uint63); (62%uint63, 39%uint63); (42%uint63, 30%uint63); (62%uint63, 39%uint63); (44%uint63, 30%uint63); (62%uint63, 39%uint63); (46%uint63, 30%uint63); (62%uint63, 39%uint63); (48%uint63, 30%uint63); (50%uint63, 30%uint63); (50%uint63, 30%uint63); (26%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (7%uint63, 43%uint63); (7%uint63, 45%uint63); (54%uint63, 30%uint63); (6%uint63, 11%uint63); (7%uint63, 47%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (24%uint63, 3%uint63); (37%uint63, 4%uint63); (38%uint63, 5%uint63); (39%uint63, 6%uint63); (40%uint63, 7%uint63); (42%uint63, 8%uint63); (44%uint63, 9%uint63); (45%uint63, 10%uint63); (45%uint63, 10%uint63); (34%uint63, 12%uint63); (53%uint63, 13%uint63); (24%uint63, 23%uint63); (34%uint63, 15%uint63); (54%uint63, 16%uint63); (24%uint63, 41%uint63); (42%uint63, 19%uint63); (39%uint63, 22%uint63); (44%uint63, 21%uint63); (38%uint63, 18%uint63); (45%uint63, 10%uint63); (40%uint63, 17%uint63); (37%uint63, 20%uint63); (34%uint63, 26%uint63); (24%uint63, 43%uint63); (54%uint63, 25%uint63); (42%uint63, 30%uint63); (42%uint63, 30%uint63); (39%uint63, 35%uint63); (44%uint63, 21%uint63); (39%uint63, 36%uint63); (38%uint63, 29%uint63); (38%uint63, 31%uint63); (34%uint63, 12%uint63); (40%uint63, 27%uint63); (40%uint63, 28%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (37%uint63, 32%uint63); (34%uint63, 63%uint63); (37%uint63, 33%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (24%uint63, 43%uint63); (24%uint63, 43%uint63); (24%uint63, 43%uint63); (55%uint63, 16%uint63); (24%uint63, 43%uint63); (56%uint63, 16%uint63); (24%uint63, 43%uint63); (34%uint63, 49%uint63); (34%uint63, 51%uint63); (34%uint63, 57%uint63); (34%uint63, 58%uint63); (61%uint63, 16%uint63); (62%uint63, 16%uint63); (62%uint63, 16%uint63); (62%uint63, 16%uint63); (34%uint63, 59%uint63); (34%uint63, 60%uint63); (54%uint63, 46%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB1LC_1LA0LE_0RA0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB1RC_1RA0RE_0LA0LG_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB1LC_1LA0LE_0RA1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB1RC_1RA0RE_0LA1LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0LD_0LB1LC_1LA0RG_0RA0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0RD_0RB1RC_1RA0LG_0LA0LG_0RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LB_1RE0LC_0RA1LB_0RA1RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD1RB_1LE0RC_0LA1RB_0LA1LF_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE0LB_0RB0LB_1RC---_0LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LA0RD_0RE0RB_0LB0RB_1LC---_0RF0LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_1LE0LB_0RA1RC_1RC---_0LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LA0RD_1RE0RB_0LA1LC_1LC---_0RF0LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE1LG_1RA---_1RG0RE_0LC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LA0RD_0LE1RG_1LA---_1LG0LE_0RC0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_1LE0LF_1RA0LB_0RA0RD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LA0RD_1RE0RF_1LA0RB_0LA0LD_0RB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LD_1LE0LF_1RA0LB_0RA0RD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD0RD_1RE0RF_1LA0RB_0LA0LD_0RB---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LB_---1RA_0RC0LD_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RB_---1LA_0LC0RD_0RD0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LB_---1RA_0RC0LD_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RB_---1LA_0LC0RD_1RF0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LB_---1RE_0LF0RF_1RE1RG_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RB_---1LE_0RF0LF_1LE1LG_1LA0LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_---0LE_0LF0RF_1RE1RG_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_---0RE_0RF0LF_1LE1LG_1LA0LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_13 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RA1LD_1LE0LD_1LB0RE_---1RG_1LD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RC_0LA1RD_1RE0RD_1RB0LE_---1LG_1RD1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_14 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RA1LD_1LE0LD_1LB0RE_---1RG_1LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RC_0LA1RD_1RE0RD_1RB0LE_---1LG_1RG1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_15 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LD1LB_0LE0RA_0RF0LC_1LG1RE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RD_0RD1RB_0RE0LA_0LF0RC_1RG1LE_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_16 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LG0LD_1LE0RE_1RA0RG_0RA---_0LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RG0RD_1RE0LE_1LA0LG_0LA---_0RD0RC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_17 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LB_0RA0RE_1RF1RG_0RC1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RD_1LD0RB_0LA0LE_1LF1LG_0LC1LE_0LE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_18 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RG1LD_0LE0RC_0LF0LC_1RG1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LG1RD_0RE0LC_0RF0RC_1LG1LD_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_19 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_---1RA_1LB0LA_0LG1RG_1RC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_---1LA_1RB0RA_0RG1LG_1LC0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_20 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0RC_1RE0RF_1LB0LD_0LG1RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0LC_1LE0LF_1RB0RD_0RG1LA_0RE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_21 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RG0LD_1RE0LB_1RA0LG_0RB---_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LG0RD_1LE0RB_1LA0RG_0LB---_0RC0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_22 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RG0LD_1RE0LB_1RA0LG_1RD---_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LG0RD_1LE0RB_1LA0RG_1LD---_0RC0LC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RA0RD_1RC1LE_0LD0LC_1RA0RG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LA0LD_1LC1RE_0RD0RC_1LA0LG_---0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_24 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_---0RE_1RA0RC_0LG0RA_1LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_---0LE_1LA0LC_0RG0LA_1RB1LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_25 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_---0RE_1RA1RC_0LG0RA_1LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_---0LE_1LA1LC_0RG0LA_1RB1LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_26 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_0LB1RE_0RA0RG_1LB0RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_0RB1LE_0LA0LG_1RB0LD_---0LC") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_27 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_0RA1RE_1RD1RG_0RC0RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_0LA1LE_1LD1LG_0LC0LE_0LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_28 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_0RA1RE_1RD1RG_0RC0RE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_0LA1LE_1LD1LG_0LC0LE_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_29 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_1RG1RE_1LA---_0RC0RD_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_1LG1LE_1RA---_0LC0LD_0LA1LD") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_30 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LD0RD_1RE1LB_0RA1RG_---0RB_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RG_0RD0LD_1LE1RB_0LA1LG_---0LB_0RC0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_31 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LF0RD_---1RE_1RC0RG_1RA0LB_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RG_0RF0LD_---1LE_1LC0LG_1LA0RB_1RC0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_32 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_0RA0LB_1RF1LB_---0RG_0LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_0LA0RB_1LF1RB_---0LG_0RD0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_33 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD1LD_1LE0RE_1RF0LB_---0RG_1LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LD_0RD1RD_1RE0LE_1LF0RB_---0LG_1RA1LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_34 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LC_1RE0RE_0RG0RB_---0LG_0RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LD_1RA0RC_1LE0LE_0LG0LB_---0RG_0LA1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_35 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RA0LD_0LE0LA_0LB1LG_0RC---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LD_1LA0RD_0RE0RA_0RB1RG_0LC---_0RC0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_36 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RA1LD_0LE0RG_1RF0LF_1RA0RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LD_1LA1RD_0RE0LG_1LF0RF_1LA0LA_---0RB") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_37 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LG_---0RF_1LF0RA_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RG_---0LF_1RF0LA_0RC1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_38 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LG_---0RF_1LF0RA_0RG0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RG_---0LF_1RF0LA_0LG0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_39 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_0LC0LB_0RA1RE_1RB1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_0RC0RB_0LA1LE_1LB1LG_0LD---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_40 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_0RC0RA_0LE1LD_0RB0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LE_1LD0RB_0LC0LA_0RE1RD_0LB0LG_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_41 : ~halts (TM_from_str "1RB1RF_1LC1RF_0RG1LD_0LE0RC_0LF0LC_1RG1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LF_0LG1RD_0RE0LC_0RF0RC_1LG1LD_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_42 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1RD_1LF1LE_0LF0LD_1LG0RA_1RC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_---1LD_1RF1RE_0RF0RD_1RG0LA_1LC0RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_43 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA0RD_1RE0LE_0LB---_1RE0RC_1LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA0LD_1LE0RE_0RB---_1LE0LC_1RB0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_44 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA0RD_1RE0LE_0LB---_1RG0RC_1LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA0LD_1LE0RE_0RB---_1LG0LC_1RB0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_45 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA0RD_1RG0LE_0LB---_1RE0RC_1LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA0LD_1LG0RE_0RB---_1LE0LC_1RB0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_46 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RB0LD_1LE0LD_1RA0LB_0RE---_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LB0RD_1RE0RD_1LA0RB_0LE---_0RG0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_47 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RB0LD_1LE1LG_1RA0LE_0RB---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LB0RD_1RE1RG_1LA0RE_0LB---_0RC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_48 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD1LD_1LE0RA_1LC0LE_0RC1LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD1RD_1RE0LA_1RC0RE_0LC1RD_---1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_49 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1RF_1LE1RB_1LF0RA_0LG0RC_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC---_0LD1LF_1RE1LB_1RF0LA_0RG0LC_0RA0RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_50 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RC_1LE0RG_0LG0LA_1LG1LF_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LC_1RE0LG_0RG0RA_1RG1RF_0LA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_51 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD0LG_1RE---_1LF1RF_1RB1LG_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD0RG_1LE---_1RF1LF_1LB1RG_0RF0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_52 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RE_1LE1RD_---1RA_0LG0RA_1LB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0LE_1RE1LD_---1LA_0RG0LA_1RB1RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_53 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RE_1RE1LC_1RA0LF_1LB1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD0LE_1LE1RC_1LA0RF_1RB1LG_1RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_54 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RG_0RA0LE_0LG1LD_1RB---_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1LG_0LA0RE_0RG1RD_1LB---_1RB0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_55 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0LD_1RE1LC_0RA0RG_0RB1RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0RD_1LE1RC_0LA0LG_0LB1LA_---0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_56 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0LD_1RE1LC_0RA0RG_0RB1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0RD_1LE1RC_0LA0LG_0LB1LA_---1LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_57 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0LD_0RE0RB_0LF---_1LG1LC_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0RD_0LE0LB_0RF---_1RG1RC_0RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_58 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_1LC0LB_0LC1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LA_1RB1RE_1RC0RB_0RC1LG_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_59 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RG_1LE0LD_1RF1LD_---0RA_0RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LG_1RE0RD_1LF1RD_---0LA_0LC1RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_60 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RG_0LE0RF_0LF1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD1LG_0RE0LF_0RF1RE_1LA0RF_---0LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_61 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RB_1LE1LB_1LF0LC_0RG0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LB_1RE1RB_1RF0RC_0LG0RD_---1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_62 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RA_1LB0LD_0LC0LE_0LF0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LA_1RB0RD_0RC0RE_0RF0LG_1RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_63 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RB_1LE0LD_1RA0LC_0RE1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LB_1RE0RD_1LA0RC_0LE1LG_0LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_64 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LC_1LE0LC_1RF1LF_0RG0RA_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RC_1RE0RC_1LF1RF_0LG0LA_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_65 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LD_0RE0RB_0LF---_1LG1LC_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RD_0LE0LB_0RF---_1RG1RC_0RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_66 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LD_1RE0RB_1LD---_1LG1LC_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RD_1LE0LB_1RD---_1RG1RC_0RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_67 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LD_0RE0RB_0LF---_1LG1LC_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD0RD_0LE0LB_0RF---_1RG1RC_0RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_68 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1LC_1RE1LE_1RF0LB_0RG1RB_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD1RC_1LE1RE_1LF0RB_0LG1LB_---0LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_69 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0RE_1LE0LG_0LA---_0LG0LB_1LB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0LE_1RE0RG_0RA---_0RG0RB_1RB1RF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_70 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0RE_1LE0LG_0LA0LB_0LG---_1LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0LE_1RE0RG_0RA0RB_0RG---_1RB1RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_71 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RB_1LE0LG_0LA0LB_0LG---_1LB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD1LB_1RE0RG_0RA0RB_0RG---_1RB1RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_72 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RB_1RE0LE_1LB1LG_0LE---_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD1LB_1LE0RE_1RB1RG_0RE---_0RE0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_73 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RB_0LA0LE_0LF1LC_0RD0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LB_0RA0RE_0RF1RC_0LD0LG_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_74 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RB_0LA0LE_0LF1LC_0RD0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LB_0RA0RE_0RF1RC_0LD0LG_1RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_75 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RB_0LE0LC_1LA1LE_0RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LB_0RE0RC_1RA1RE_0LG0RC_---0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_76 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RB_1LE0LC_1LB1LA_1RG1LG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LB_1RE0RC_1RB1RA_1LG1RG_---0RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_77 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LC_0RA0LE_1LA1LB_0RG0LG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RC_0LA0RE_1RA1RB_0LG0RG_---1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_78 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LC_1RE0LE_1LA1LB_0RG0LG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RC_1LE0RE_1RA1RB_0LG0RG_---1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_79 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1LF0LE_1LC0LB_1RG0RB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1RF0RE_1RC0RB_1LG0LB_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_80 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RB0LE_1LC0LB_1RG0LB_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LB0RE_1RC0RB_1LG0RB_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_81 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RB0LE_1LC0LB_1RG1RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LB0RE_1RC0RB_1LG1LD_---1RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_82 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RB0LE_1LC0LB_1RG1RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LB0RE_1RC0RB_1LG1LD_---1LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_83 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LF_0LE0RA_0LC1LC_1RG0LD_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0RF_0RE0LA_0RC1RC_1LG0RD_1RE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_84 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0RA_1LE0LC_0LF0LD_1RB1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD0LA_1RE0RC_0RF0RD_1LB1LG_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_85 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1LC_1LE0LD_1LA0RA_0RA1RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1RC_1RE0RD_1RA0LA_0LA1LG_---0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_073_86 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0RA_0LE0LC_1RB1LC_1RG1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0LA_0RE0RC_1LB1RC_1LG1RD_---1LA") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_073_87 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD1RG_1LF0LE_0LD1LD_1RA0RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD1LG_1RF0RE_0RD1RD_1LA0LF_0RD---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_88 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_1RA1LC_0LD0LE_1RG1LG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_1LA1RC_0RD0RE_1LG1RG_---0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_89 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1LB0LC_1RC0LE_1RG1RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0LA_1RB0RC_1LC0RE_1LG1LE_---1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_90 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RA_1LB0LE_1LD0RB_1RE0LG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0LA_1RB0RE_1RD0LB_1LE0RG_0LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_91 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RA_1LB0LE_1LD0RB_1RE0LG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0LA_1RB0RE_1RD0LB_1LE0RG_1RB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_92 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RB_0LE0LC_1RA0LD_0RA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LB_0RE0RC_1LA0RD_0LA1LG_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_93 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1LB0LE_1LD0RB_1RB---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0LA_1RB0RE_1RD0LB_1LB---_1LE0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_94 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1LB0LE_1LD0RB_1RE---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0LA_1RB0RE_1RD0LB_1LE---_1LE0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_073_95 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LA_1RA0LE_0LF1LE_1LB1LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RA_1LA0RE_0RF1RE_1RB1RC_---1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_96 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RB_1RE0LC_1LE0LF_1RA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LB_1LE0RC_1RE0RF_1LA0RD_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_97 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LA_0LA1RE_---1LC_0RE0LE_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RA_0RA1LE_---1RC_0LE0RE_0LA0LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_073_98 : ~halts (TM_from_str "1RB1RF_1RC1LA_0RD0RE_1RE0LF_0LA1RG_1LD1LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1RA_0LD0LE_1LE0RF_0RA1LG_1RD1RC_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_073_99 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0LD_1LC1LE_0RC0LB_1RE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0RD_1RC1RE_0LC0RB_1LE1LG_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
