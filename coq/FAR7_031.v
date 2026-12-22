(* FAR7_031.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 31/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (32%uint63, 20%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (32%uint63, 33%uint63); (32%uint63, 34%uint63); (57%uint63, 23%uint63); (58%uint63, 24%uint63); (59%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 30%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (36%uint63, 53%uint63); (42%uint63, 54%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (35%uint63, 20%uint63); (44%uint63, 55%uint63); (45%uint63, 56%uint63); (32%uint63, 39%uint63); (32%uint63, 40%uint63); (32%uint63, 41%uint63); (32%uint63, 43%uint63); (50%uint63, 60%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (32%uint63, 46%uint63); (32%uint63, 46%uint63); (5%uint63, 16%uint63); (37%uint63, 20%uint63); (38%uint63, 20%uint63); (5%uint63, 17%uint63); (5%uint63, 11%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (47%uint63, 20%uint63); (48%uint63, 20%uint63); (49%uint63, 20%uint63); (5%uint63, 12%uint63); (52%uint63, 20%uint63); (5%uint63, 13%uint63); (5%uint63, 14%uint63); (52%uint63, 20%uint63); (5%uint63, 27%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (5%uint63, 29%uint63); (32%uint63, 34%uint63); (32%uint63, 34%uint63); (32%uint63, 34%uint63); (32%uint63, 34%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63); (32%uint63, 34%uint63); (32%uint63, 34%uint63); (5%uint63, 10%uint63); (5%uint63, 10%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (31%uint63, 6%uint63); (32%uint63, 7%uint63); (33%uint63, 8%uint63); (34%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (11%uint63, 16%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (12%uint63, 21%uint63); (12%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (13%uint63, 26%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (13%uint63, 29%uint63); (13%uint63, 30%uint63); (14%uint63, 35%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (11%uint63, 40%uint63); (11%uint63, 41%uint63); (11%uint63, 42%uint63); (11%uint63, 43%uint63); (15%uint63, 53%uint63); (15%uint63, 54%uint63); (15%uint63, 55%uint63); (15%uint63, 56%uint63); (15%uint63, 57%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 46%uint63); (13%uint63, 51%uint63); (13%uint63, 52%uint63); (13%uint63, 52%uint63); (32%uint63, 58%uint63); (32%uint63, 59%uint63); (32%uint63, 60%uint63); (32%uint63, 60%uint63); (14%uint63, 62%uint63); (14%uint63, 62%uint63); (31%uint63, 47%uint63); (31%uint63, 48%uint63); (31%uint63, 49%uint63); (31%uint63, 50%uint63); (31%uint63, 50%uint63); (33%uint63, 63%uint63); (33%uint63, 63%uint63); (33%uint63, 63%uint63); (11%uint63, 43%uint63); (15%uint63, 57%uint63); (34%uint63, 9%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 4%uint63); (22%uint63, 6%uint63); (9%uint63, 5%uint63); (10%uint63, 11%uint63); (7%uint63, 39%uint63); (24%uint63, 47%uint63); (26%uint63, 48%uint63); (28%uint63, 49%uint63); (29%uint63, 50%uint63); (12%uint63, 13%uint63); (31%uint63, 51%uint63); (14%uint63, 15%uint63); (33%uint63, 52%uint63); (16%uint63, 17%uint63); (35%uint63, 53%uint63); (18%uint63, 19%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (7%uint63, 40%uint63); (22%uint63, 25%uint63); (7%uint63, 41%uint63); (22%uint63, 27%uint63); (7%uint63, 42%uint63); (22%uint63, 30%uint63); (22%uint63, 32%uint63); (7%uint63, 43%uint63); (22%uint63, 34%uint63); (7%uint63, 44%uint63); (22%uint63, 36%uint63); (7%uint63, 45%uint63); (22%uint63, 37%uint63); (7%uint63, 46%uint63); (7%uint63, 46%uint63); (22%uint63, 37%uint63); (8%uint63, 55%uint63); (8%uint63, 56%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (8%uint63, 61%uint63); (8%uint63, 61%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (16%uint63, 2%uint63); (18%uint63, 3%uint63); (18%uint63, 4%uint63); (18%uint63, 5%uint63); (18%uint63, 6%uint63); (18%uint63, 7%uint63); (18%uint63, 8%uint63); (18%uint63, 9%uint63); (18%uint63, 10%uint63); (18%uint63, 10%uint63); (23%uint63, 24%uint63); (28%uint63, 27%uint63); (30%uint63, 31%uint63); (14%uint63, 17%uint63); (34%uint63, 37%uint63); (14%uint63, 22%uint63); (16%uint63, 11%uint63); (14%uint63, 25%uint63); (42%uint63, 50%uint63); (43%uint63, 51%uint63); (48%uint63, 53%uint63); (16%uint63, 12%uint63); (14%uint63, 29%uint63); (18%uint63, 33%uint63); (16%uint63, 13%uint63); (48%uint63, 53%uint63); (18%uint63, 40%uint63); (14%uint63, 36%uint63); (16%uint63, 15%uint63); (14%uint63, 38%uint63); (18%uint63, 45%uint63); (18%uint63, 35%uint63); (18%uint63, 32%uint63); (14%uint63, 47%uint63); (18%uint63, 41%uint63); (16%uint63, 19%uint63); (18%uint63, 58%uint63); (16%uint63, 20%uint63); (18%uint63, 44%uint63); (18%uint63, 39%uint63); (18%uint63, 60%uint63); (14%uint63, 56%uint63); (14%uint63, 57%uint63); (18%uint63, 52%uint63); (18%uint63, 46%uint63); (18%uint63, 49%uint63); (16%uint63, 21%uint63); (14%uint63, 57%uint63); (18%uint63, 55%uint63); (18%uint63, 62%uint63); (18%uint63, 63%uint63); (18%uint63, 60%uint63); (18%uint63, 63%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (16%uint63, 26%uint63); (16%uint63, 26%uint63); (18%uint63, 54%uint63); (18%uint63, 55%uint63); (18%uint63, 9%uint63); (18%uint63, 59%uint63); (18%uint63, 61%uint63); (18%uint63, 61%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (6%uint63, 5%uint63); (22%uint63, 7%uint63); (29%uint63, 10%uint63); (8%uint63, 9%uint63); (38%uint63, 13%uint63); (31%uint63, 17%uint63); (40%uint63, 14%uint63); (11%uint63, 12%uint63); (52%uint63, 23%uint63); (42%uint63, 18%uint63); (15%uint63, 16%uint63); (52%uint63, 26%uint63); (52%uint63, 32%uint63); (48%uint63, 20%uint63); (21%uint63, 25%uint63); (6%uint63, 19%uint63); (52%uint63, 35%uint63); (43%uint63, 49%uint63); (52%uint63, 41%uint63); (48%uint63, 28%uint63); (22%uint63, 37%uint63); (6%uint63, 24%uint63); (45%uint63, 53%uint63); (30%uint63, 33%uint63); (6%uint63, 27%uint63); (57%uint63, 53%uint63); (52%uint63, 60%uint63); (22%uint63, 50%uint63); (48%uint63, 47%uint63); (29%uint63, 56%uint63); (6%uint63, 34%uint63); (44%uint63, 46%uint63); (57%uint63, 53%uint63); (6%uint63, 36%uint63); (57%uint63, 53%uint63); (31%uint63, 17%uint63); (22%uint63, 54%uint63); (57%uint63, 53%uint63); (22%uint63, 58%uint63); (6%uint63, 39%uint63); (22%uint63, 59%uint63); (40%uint63, 14%uint63); (48%uint63, 61%uint63); (40%uint63, 14%uint63); (51%uint63, 46%uint63); (52%uint63, 60%uint63); (22%uint63, 59%uint63); (11%uint63, 55%uint63); (31%uint63, 17%uint63); (48%uint63, 61%uint63); (29%uint63, 56%uint63); (11%uint63, 55%uint63); (31%uint63, 17%uint63); (62%uint63, 16%uint63); (52%uint63, 23%uint63); (40%uint63, 14%uint63); (31%uint63, 17%uint63); (31%uint63, 17%uint63); (6%uint63, 63%uint63); (52%uint63, 60%uint63); (48%uint63, 20%uint63); (57%uint63, 53%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (27%uint63, 21%uint63); (45%uint63, 24%uint63); (45%uint63, 28%uint63); (45%uint63, 34%uint63); (45%uint63, 41%uint63); (45%uint63, 46%uint63); (45%uint63, 46%uint63); (45%uint63, 46%uint63); (45%uint63, 46%uint63); (45%uint63, 46%uint63); (31%uint63, 22%uint63); (13%uint63, 23%uint63); (14%uint63, 29%uint63); (44%uint63, 25%uint63); (13%uint63, 26%uint63); (14%uint63, 36%uint63); (56%uint63, 33%uint63); (53%uint63, 30%uint63); (15%uint63, 39%uint63); (13%uint63, 32%uint63); (45%uint63, 55%uint63); (14%uint63, 43%uint63); (31%uint63, 40%uint63); (60%uint63, 35%uint63); (13%uint63, 37%uint63); (15%uint63, 49%uint63); (14%uint63, 47%uint63); (13%uint63, 42%uint63); (16%uint63, 6%uint63); (13%uint63, 59%uint63); (60%uint63, 38%uint63); (14%uint63, 50%uint63); (15%uint63, 54%uint63); (45%uint63, 55%uint63); (56%uint63, 52%uint63); (60%uint63, 48%uint63); (15%uint63, 61%uint63); (13%uint63, 51%uint63); (16%uint63, 6%uint63); (15%uint63, 61%uint63); (14%uint63, 62%uint63); (31%uint63, 57%uint63); (45%uint63, 55%uint63); (16%uint63, 6%uint63); (44%uint63, 25%uint63); (56%uint63, 33%uint63); (13%uint63, 59%uint63); (13%uint63, 51%uint63); (14%uint63, 29%uint63); (45%uint63, 55%uint63); (16%uint63, 6%uint63); (15%uint63, 61%uint63); (13%uint63, 51%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (47%uint63, 23%uint63); (47%uint63, 26%uint63); (47%uint63, 30%uint63); (47%uint63, 31%uint63); (47%uint63, 37%uint63); (47%uint63, 62%uint63); (47%uint63, 62%uint63); (47%uint63, 62%uint63); (47%uint63, 62%uint63); (38%uint63, 22%uint63); (53%uint63, 24%uint63); (44%uint63, 25%uint63); (14%uint63, 28%uint63); (59%uint63, 27%uint63); (56%uint63, 33%uint63); (14%uint63, 32%uint63); (15%uint63, 39%uint63); (55%uint63, 36%uint63); (56%uint63, 35%uint63); (56%uint63, 40%uint63); (15%uint63, 48%uint63); (59%uint63, 34%uint63); (14%uint63, 42%uint63); (59%uint63, 41%uint63); (38%uint63, 49%uint63); (56%uint63, 45%uint63); (47%uint63, 54%uint63); (16%uint63, 6%uint63); (59%uint63, 43%uint63); (14%uint63, 46%uint63); (15%uint63, 52%uint63); (14%uint63, 50%uint63); (47%uint63, 54%uint63); (59%uint63, 51%uint63); (15%uint63, 58%uint63); (55%uint63, 57%uint63); (16%uint63, 6%uint63); (53%uint63, 24%uint63); (15%uint63, 63%uint63); (14%uint63, 60%uint63); (16%uint63, 6%uint63); (47%uint63, 26%uint63); (44%uint63, 25%uint63); (55%uint63, 36%uint63); (47%uint63, 54%uint63); (38%uint63, 49%uint63); (16%uint63, 6%uint63); (47%uint63, 26%uint63); (15%uint63, 63%uint63); (59%uint63, 51%uint63); (56%uint63, 61%uint63); (16%uint63, 6%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (28%uint63, 21%uint63); (41%uint63, 24%uint63); (59%uint63, 27%uint63); (59%uint63, 31%uint63); (59%uint63, 35%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (42%uint63, 22%uint63); (57%uint63, 23%uint63); (14%uint63, 30%uint63); (46%uint63, 25%uint63); (60%uint63, 26%uint63); (14%uint63, 34%uint63); (54%uint63, 29%uint63); (28%uint63, 38%uint63); (60%uint63, 32%uint63); (15%uint63, 37%uint63); (62%uint63, 33%uint63); (14%uint63, 40%uint63); (60%uint63, 36%uint63); (15%uint63, 43%uint63); (62%uint63, 39%uint63); (14%uint63, 44%uint63); (16%uint63, 58%uint63); (42%uint63, 47%uint63); (60%uint63, 45%uint63); (15%uint63, 50%uint63); (28%uint63, 56%uint63); (41%uint63, 24%uint63); (16%uint63, 58%uint63); (15%uint63, 52%uint63); (14%uint63, 49%uint63); (41%uint63, 24%uint63); (57%uint63, 61%uint63); (62%uint63, 51%uint63); (15%uint63, 63%uint63); (16%uint63, 58%uint63); (60%uint63, 53%uint63); (16%uint63, 58%uint63); (14%uint63, 49%uint63); (41%uint63, 24%uint63); (60%uint63, 26%uint63); (42%uint63, 47%uint63); (59%uint63, 27%uint63); (17%uint63, 7%uint63); (28%uint63, 56%uint63); (59%uint63, 27%uint63); (14%uint63, 30%uint63); (41%uint63, 24%uint63); (16%uint63, 58%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (31%uint63, 21%uint63); (60%uint63, 25%uint63); (60%uint63, 28%uint63); (60%uint63, 33%uint63); (60%uint63, 36%uint63); (60%uint63, 40%uint63); (60%uint63, 49%uint63); (60%uint63, 56%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (52%uint63, 22%uint63); (59%uint63, 23%uint63); (14%uint63, 29%uint63); (59%uint63, 26%uint63); (57%uint63, 24%uint63); (14%uint63, 32%uint63); (59%uint63, 30%uint63); (57%uint63, 27%uint63); (15%uint63, 44%uint63); (14%uint63, 38%uint63); (47%uint63, 46%uint63); (15%uint63, 51%uint63); (57%uint63, 34%uint63); (59%uint63, 35%uint63); (14%uint63, 42%uint63); (57%uint63, 37%uint63); (59%uint63, 39%uint63); (15%uint63, 62%uint63); (14%uint63, 45%uint63); (57%uint63, 41%uint63); (59%uint63, 43%uint63); (15%uint63, 62%uint63); (14%uint63, 55%uint63); (16%uint63, 6%uint63); (15%uint63, 62%uint63); (52%uint63, 53%uint63); (47%uint63, 46%uint63); (14%uint63, 55%uint63); (57%uint63, 50%uint63); (59%uint63, 48%uint63); (16%uint63, 6%uint63); (60%uint63, 25%uint63); (59%uint63, 23%uint63); (59%uint63, 48%uint63); (15%uint63, 62%uint63); (57%uint63, 54%uint63); (60%uint63, 25%uint63); (57%uint63, 54%uint63); (60%uint63, 28%uint63); (47%uint63, 46%uint63); (18%uint63, 8%uint63); (16%uint63, 6%uint63); (59%uint63, 26%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (43%uint63, 23%uint63); (43%uint63, 25%uint63); (43%uint63, 31%uint63); (43%uint63, 33%uint63); (43%uint63, 38%uint63); (43%uint63, 53%uint63); (43%uint63, 55%uint63); (43%uint63, 61%uint63); (43%uint63, 61%uint63); (49%uint63, 22%uint63); (57%uint63, 26%uint63); (54%uint63, 24%uint63); (59%uint63, 32%uint63); (54%uint63, 27%uint63); (14%uint63, 28%uint63); (59%uint63, 37%uint63); (15%uint63, 39%uint63); (58%uint63, 44%uint63); (15%uint63, 41%uint63); (54%uint63, 34%uint63); (14%uint63, 30%uint63); (54%uint63, 36%uint63); (59%uint63, 45%uint63); (15%uint63, 47%uint63); (59%uint63, 48%uint63); (14%uint63, 35%uint63); (54%uint63, 46%uint63); (16%uint63, 63%uint63); (15%uint63, 52%uint63); (16%uint63, 63%uint63); (15%uint63, 56%uint63); (58%uint63, 62%uint63); (49%uint63, 51%uint63); (14%uint63, 40%uint63); (59%uint63, 60%uint63); (16%uint63, 63%uint63); (14%uint63, 42%uint63); (43%uint63, 23%uint63); (15%uint63, 56%uint63); (57%uint63, 26%uint63); (16%uint63, 63%uint63); (54%uint63, 46%uint63); (43%uint63, 23%uint63); (54%uint63, 46%uint63); (16%uint63, 63%uint63); (43%uint63, 25%uint63); (58%uint63, 44%uint63); (43%uint63, 25%uint63); (14%uint63, 50%uint63); (54%uint63, 46%uint63); (49%uint63, 51%uint63); (17%uint63, 7%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (47%uint63, 23%uint63); (47%uint63, 28%uint63); (47%uint63, 32%uint63); (47%uint63, 34%uint63); (47%uint63, 42%uint63); (47%uint63, 57%uint63); (47%uint63, 57%uint63); (47%uint63, 57%uint63); (47%uint63, 57%uint63); (38%uint63, 22%uint63); (61%uint63, 25%uint63); (48%uint63, 24%uint63); (61%uint63, 30%uint63); (14%uint63, 27%uint63); (51%uint63, 39%uint63); (15%uint63, 44%uint63); (58%uint63, 29%uint63); (61%uint63, 36%uint63); (14%uint63, 31%uint63); (15%uint63, 49%uint63); (58%uint63, 33%uint63); (61%uint63, 40%uint63); (58%uint63, 35%uint63); (61%uint63, 45%uint63); (14%uint63, 37%uint63); (15%uint63, 56%uint63); (47%uint63, 54%uint63); (38%uint63, 50%uint63); (14%uint63, 43%uint63); (61%uint63, 52%uint63); (58%uint63, 41%uint63); (15%uint63, 62%uint63); (16%uint63, 60%uint63); (14%uint63, 46%uint63); (15%uint63, 62%uint63); (51%uint63, 59%uint63); (47%uint63, 54%uint63); (16%uint63, 60%uint63); (61%uint63, 25%uint63); (51%uint63, 39%uint63); (14%uint63, 53%uint63); (15%uint63, 62%uint63); (48%uint63, 24%uint63); (61%uint63, 52%uint63); (16%uint63, 60%uint63); (58%uint63, 55%uint63); (47%uint63, 54%uint63); (38%uint63, 50%uint63); (17%uint63, 7%uint63); (47%uint63, 28%uint63); (16%uint63, 60%uint63); (61%uint63, 52%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (42%uint63, 23%uint63); (42%uint63, 27%uint63); (42%uint63, 31%uint63); (42%uint63, 33%uint63); (42%uint63, 34%uint63); (42%uint63, 52%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (46%uint63, 22%uint63); (55%uint63, 24%uint63); (58%uint63, 25%uint63); (14%uint63, 28%uint63); (59%uint63, 29%uint63); (48%uint63, 38%uint63); (58%uint63, 32%uint63); (15%uint63, 40%uint63); (14%uint63, 30%uint63); (15%uint63, 45%uint63); (58%uint63, 37%uint63); (59%uint63, 35%uint63); (58%uint63, 39%uint63); (58%uint63, 49%uint63); (14%uint63, 36%uint63); (15%uint63, 57%uint63); (59%uint63, 44%uint63); (46%uint63, 50%uint63); (59%uint63, 47%uint63); (16%uint63, 60%uint63); (15%uint63, 62%uint63); (48%uint63, 61%uint63); (15%uint63, 62%uint63); (14%uint63, 41%uint63); (16%uint63, 60%uint63); (42%uint63, 56%uint63); (14%uint63, 43%uint63); (48%uint63, 38%uint63); (59%uint63, 51%uint63); (55%uint63, 54%uint63); (14%uint63, 53%uint63); (58%uint63, 49%uint63); (15%uint63, 62%uint63); (14%uint63, 28%uint63); (42%uint63, 27%uint63); (58%uint63, 25%uint63); (16%uint63, 60%uint63); (42%uint63, 56%uint63); (42%uint63, 27%uint63); (17%uint63, 7%uint63); (46%uint63, 50%uint63); (16%uint63, 60%uint63); (58%uint63, 49%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (28%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 25%uint63); (46%uint63, 27%uint63); (46%uint63, 31%uint63); (46%uint63, 36%uint63); (46%uint63, 54%uint63); (46%uint63, 57%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (50%uint63, 22%uint63); (45%uint63, 24%uint63); (60%uint63, 26%uint63); (14%uint63, 32%uint63); (60%uint63, 30%uint63); (49%uint63, 29%uint63); (60%uint63, 34%uint63); (51%uint63, 48%uint63); (14%uint63, 33%uint63); (53%uint63, 35%uint63); (60%uint63, 38%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (58%uint63, 42%uint63); (14%uint63, 37%uint63); (60%uint63, 40%uint63); (15%uint63, 52%uint63); (63%uint63, 47%uint63); (15%uint63, 52%uint63); (63%uint63, 59%uint63); (15%uint63, 52%uint63); (14%uint63, 39%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (46%uint63, 25%uint63); (51%uint63, 48%uint63); (14%uint63, 41%uint63); (50%uint63, 55%uint63); (46%uint63, 25%uint63); (46%uint63, 23%uint63); (51%uint63, 48%uint63); (16%uint63, 6%uint63); (46%uint63, 25%uint63); (60%uint63, 40%uint63); (45%uint63, 62%uint63); (15%uint63, 52%uint63); (60%uint63, 40%uint63); (46%uint63, 25%uint63); (14%uint63, 56%uint63); (46%uint63, 23%uint63); (60%uint63, 40%uint63); (14%uint63, 32%uint63); (46%uint63, 25%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (59%uint63, 24%uint63); (59%uint63, 31%uint63); (59%uint63, 41%uint63); (59%uint63, 42%uint63); (59%uint63, 43%uint63); (59%uint63, 44%uint63); (59%uint63, 48%uint63); (59%uint63, 55%uint63); (59%uint63, 55%uint63); (62%uint63, 23%uint63); (15%uint63, 40%uint63); (37%uint63, 32%uint63); (63%uint63, 33%uint63); (17%uint63, 27%uint63); (50%uint63, 21%uint63); (18%uint63, 29%uint63); (15%uint63, 61%uint63); (19%uint63, 34%uint63); (15%uint63, 61%uint63); (63%uint63, 38%uint63); (14%uint63, 22%uint63); (51%uint63, 39%uint63); (20%uint63, 10%uint63); (18%uint63, 46%uint63); (18%uint63, 46%uint63); (59%uint63, 31%uint63); (51%uint63, 45%uint63); (14%uint63, 28%uint63); (16%uint63, 25%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (14%uint63, 30%uint63); (19%uint63, 34%uint63); (17%uint63, 35%uint63); (63%uint63, 38%uint63); (17%uint63, 36%uint63); (50%uint63, 21%uint63); (59%uint63, 31%uint63); (17%uint63, 27%uint63); (17%uint63, 27%uint63); (17%uint63, 27%uint63); (63%uint63, 38%uint63); (15%uint63, 61%uint63); (15%uint63, 61%uint63); (15%uint63, 61%uint63); (60%uint63, 21%uint63); (50%uint63, 21%uint63); (16%uint63, 47%uint63); (59%uint63, 24%uint63); (59%uint63, 24%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (16%uint63, 3%uint63); (31%uint63, 4%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (35%uint63, 7%uint63); (36%uint63, 8%uint63); (39%uint63, 9%uint63); (40%uint63, 10%uint63); (40%uint63, 10%uint63); (11%uint63, 14%uint63); (11%uint63, 19%uint63); (52%uint63, 22%uint63); (44%uint63, 13%uint63); (32%uint63, 17%uint63); (11%uint63, 37%uint63); (33%uint63, 20%uint63); (36%uint63, 26%uint63); (46%uint63, 25%uint63); (35%uint63, 18%uint63); (40%uint63, 10%uint63); (31%uint63, 15%uint63); (36%uint63, 42%uint63); (36%uint63, 42%uint63); (54%uint63, 43%uint63); (39%uint63, 21%uint63); (32%uint63, 34%uint63); (32%uint63, 38%uint63); (35%uint63, 23%uint63); (35%uint63, 24%uint63); (11%uint63, 37%uint63); (11%uint63, 37%uint63); (11%uint63, 37%uint63); (33%uint63, 29%uint63); (11%uint63, 37%uint63); (11%uint63, 37%uint63); (46%uint63, 41%uint63); (33%uint63, 30%uint63); (11%uint63, 37%uint63); (11%uint63, 37%uint63); (54%uint63, 45%uint63); (39%uint63, 21%uint63); (31%uint63, 27%uint63); (11%uint63, 19%uint63); (31%uint63, 28%uint63); (11%uint63, 19%uint63); (11%uint63, 19%uint63); (11%uint63, 19%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (11%uint63, 37%uint63); (33%uint63, 20%uint63); (11%uint63, 37%uint63); (33%uint63, 20%uint63); (11%uint63, 19%uint63); (33%uint63, 20%uint63); (11%uint63, 19%uint63); (52%uint63, 22%uint63); (52%uint63, 22%uint63); (11%uint63, 19%uint63); (11%uint63, 19%uint63); (32%uint63, 38%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (17%uint63, 3%uint63); (32%uint63, 4%uint63); (32%uint63, 5%uint63); (32%uint63, 10%uint63); (35%uint63, 11%uint63); (36%uint63, 12%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (32%uint63, 27%uint63); (60%uint63, 13%uint63); (62%uint63, 14%uint63); (32%uint63, 15%uint63); (32%uint63, 16%uint63); (32%uint63, 20%uint63); (32%uint63, 21%uint63); (8%uint63, 26%uint63); (36%uint63, 22%uint63); (36%uint63, 23%uint63); (32%uint63, 33%uint63); (32%uint63, 34%uint63); (62%uint63, 24%uint63); (62%uint63, 25%uint63); (32%uint63, 28%uint63); (32%uint63, 29%uint63); (36%uint63, 49%uint63); (32%uint63, 46%uint63); (32%uint63, 30%uint63); (32%uint63, 31%uint63); (32%uint63, 42%uint63); (32%uint63, 43%uint63); (8%uint63, 37%uint63); (32%uint63, 27%uint63); (32%uint63, 27%uint63); (8%uint63, 18%uint63); (8%uint63, 19%uint63); (36%uint63, 50%uint63); (36%uint63, 40%uint63); (36%uint63, 41%uint63); (62%uint63, 44%uint63); (62%uint63, 45%uint63); (32%uint63, 27%uint63); (32%uint63, 27%uint63); (32%uint63, 51%uint63); (32%uint63, 54%uint63); (32%uint63, 46%uint63); (36%uint63, 53%uint63); (36%uint63, 55%uint63); (62%uint63, 52%uint63); (62%uint63, 56%uint63); (32%uint63, 31%uint63); (32%uint63, 61%uint63); (62%uint63, 59%uint63); (32%uint63, 31%uint63); (62%uint63, 59%uint63); (32%uint63, 61%uint63); (36%uint63, 63%uint63); (36%uint63, 63%uint63); (32%uint63, 29%uint63); (8%uint63, 26%uint63); (32%uint63, 21%uint63); (8%uint63, 26%uint63); (62%uint63, 45%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (15%uint63, 8%uint63); (23%uint63, 9%uint63); (5%uint63, 4%uint63); (24%uint63, 10%uint63); (5%uint63, 6%uint63); (25%uint63, 14%uint63); (11%uint63, 19%uint63); (11%uint63, 21%uint63); (5%uint63, 12%uint63); (43%uint63, 18%uint63); (44%uint63, 20%uint63); (45%uint63, 22%uint63); (5%uint63, 13%uint63); (61%uint63, 29%uint63); (63%uint63, 30%uint63); (11%uint63, 35%uint63); (38%uint63, 28%uint63); (11%uint63, 36%uint63); (40%uint63, 34%uint63); (45%uint63, 37%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 31%uint63); (44%uint63, 41%uint63); (44%uint63, 42%uint63); (25%uint63, 51%uint63); (11%uint63, 21%uint63); (11%uint63, 21%uint63); (44%uint63, 48%uint63); (63%uint63, 54%uint63); (63%uint63, 55%uint63); (25%uint63, 52%uint63); (58%uint63, 53%uint63); (62%uint63, 57%uint63); (45%uint63, 37%uint63); (5%uint63, 26%uint63); (44%uint63, 56%uint63); (5%uint63, 27%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (5%uint63, 39%uint63); (63%uint63, 30%uint63); (63%uint63, 30%uint63); (11%uint63, 36%uint63); (44%uint63, 42%uint63); (44%uint63, 42%uint63); (45%uint63, 22%uint63); (45%uint63, 22%uint63); (25%uint63, 52%uint63); (11%uint63, 21%uint63); (11%uint63, 21%uint63); (11%uint63, 36%uint63); (25%uint63, 52%uint63); (5%uint63, 49%uint63); (62%uint63, 57%uint63); (62%uint63, 57%uint63); (5%uint63, 46%uint63); (5%uint63, 50%uint63); (5%uint63, 47%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (17%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 4%uint63); (20%uint63, 5%uint63); (36%uint63, 6%uint63); (37%uint63, 7%uint63); (38%uint63, 8%uint63); (39%uint63, 9%uint63); (58%uint63, 10%uint63); (58%uint63, 10%uint63); (17%uint63, 21%uint63); (17%uint63, 22%uint63); (17%uint63, 23%uint63); (17%uint63, 24%uint63); (17%uint63, 25%uint63); (16%uint63, 11%uint63); (16%uint63, 12%uint63); (16%uint63, 13%uint63); (16%uint63, 14%uint63); (16%uint63, 15%uint63); (18%uint63, 26%uint63); (18%uint63, 27%uint63); (18%uint63, 28%uint63); (18%uint63, 29%uint63); (18%uint63, 30%uint63); (19%uint63, 31%uint63); (19%uint63, 32%uint63); (19%uint63, 33%uint63); (19%uint63, 34%uint63); (19%uint63, 35%uint63); (20%uint63, 47%uint63); (20%uint63, 48%uint63); (20%uint63, 49%uint63); (20%uint63, 50%uint63); (20%uint63, 51%uint63); (16%uint63, 40%uint63); (16%uint63, 41%uint63); (16%uint63, 42%uint63); (16%uint63, 43%uint63); (17%uint63, 44%uint63); (17%uint63, 45%uint63); (17%uint63, 46%uint63); (17%uint63, 46%uint63); (18%uint63, 52%uint63); (18%uint63, 53%uint63); (18%uint63, 53%uint63); (36%uint63, 54%uint63); (36%uint63, 55%uint63); (36%uint63, 56%uint63); (36%uint63, 57%uint63); (36%uint63, 57%uint63); (19%uint63, 62%uint63); (19%uint63, 62%uint63); (37%uint63, 59%uint63); (37%uint63, 60%uint63); (37%uint63, 61%uint63); (37%uint63, 61%uint63); (16%uint63, 43%uint63); (38%uint63, 63%uint63); (38%uint63, 63%uint63); (38%uint63, 63%uint63); (20%uint63, 51%uint63); (39%uint63, 9%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_031_00 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LD1LB_1RE0LB_0RF1RC_---0RD_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RD1RB_1LE0RB_0LF1LC_---0LD_0RA1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LD_0LF1RG_0RG0LD_0RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RD_0RF1LG_0LG0RD_0LB1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LA1LD_0LE0RE_1RF0LB_1RG1RD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RA1RD_0RE0LE_1LF0RB_1LG1LD_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_1LE1LD_0LC1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LF0RD_1RE1RD_0RC1LF_0LG1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1RD_0LA1RE_1LF0RG_0LA0LE_1LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LB_---1LD_0RA1LE_1RF0LG_0RA0RE_1RE1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_05 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LE1LD_1LC0LD_1RF1RA_0RD1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LC_1RE1RD_1RC0RD_1LF1LA_0LD1LG_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_06 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RF0LD_1LE0RC_0LB1LG_---0RB_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LD_0LF0RD_1RE0LC_0RB1RG_---0LB_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_07 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LC_0LE0RF_1LB1LE_0RA0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RC_0RE0LF_1RB1RE_0LA0LG_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_08 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LB_0LE0LD_0LF0RF_1RA1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LD_1RD0RB_0RE0RD_0RF0LF_1LA1LG_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_09 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RD1LC_1RF0RE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LD_1LD1RC_1LF0LE_1RF1RE_0LG0RE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_---0LD_1LE0RF_1LF0LE_1RD1RG_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LE_---0RD_1RE0LF_1RF0RE_1LD1LG_0LC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LB_1LE0LD_1RB0LC_1LA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RB_1RE0RD_1LB0RC_1RA0LG_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1RE1RG_1RE0RF_---0LC_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD1RB_1LE1LG_1LE0LF_---0RC_0LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RD1LB_1LA1RE_---1RF_0RC1RA_1LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LG_0LD1RB_1RA1LE_---1LF_0LC1LA_1RF0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_1RA1LE_0LF1LF_0RC0LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_1LA1RE_0RF1RF_0LC0RD_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_15 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RC_0LG0LE_1RF0LF_1LE0RB_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LC_0RG0RE_1LF0RF_1RE0LB_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_16 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LG_1RE1LE_1LE1LF_1RA1LC_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC---_1LD0RG_1LE1RE_1RE1RF_1LA1RC_0RC0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_17 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RE_1LE0LA_0LG0LF_0LD1LG_1RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC---_1LD0LE_1RE0RA_0RG0RF_0RD1RG_1LF0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_18 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1RF_1LE1RF_0RD0LF_0LG0LE_1RG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC---_1LD1LF_1RE1LF_0LD0RF_0RG0RE_1LG0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_19 : ~halts (TM_from_str "1RB0RA_1RC0LB_0RD0LA_1RE---_1LF1RF_1RB1LG_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RB_0LD0RA_1LE---_1RF1LF_1LB1RG_0RF0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_20 : ~halts (TM_from_str "1RB0RA_1RC0LB_1RD0RE_1LE0LD_1RG1LF_1LA0LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RB_1LD0LE_1RE0RD_1LG1RF_1RA0RD_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_21 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD0RE_1LB0LD_1RF0RG_0LD1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD0LE_1RB0RD_1LF0LG_0RD1RA_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_22 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RE_0RF0LE_1RF1LG_1RA---_1LG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LE_0LF0RE_1LF1RG_1LA---_1RG0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_23 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LB_0LE0LB_1RF0LD_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RB_0RE0RB_1LF0RD_1LF0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_24 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LE_0LE0LB_1RF0LD_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RE_0RE0RB_1LF0RD_1LF0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_25 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LB_1RF0LE_0LD0LB_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD1RB_1LF0RE_0RD0RB_1LF0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_26 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LD_1RF0LE_0LD0LB_1RD0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD1RD_1LF0RE_0RD0RB_1LD0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_27 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LD_1RF0LE_0LD0LB_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD1RD_1LF0RE_0RD0RB_1LF0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_28 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RA_1LE0RG_1RF0LF_0RD1LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD1LA_1RE0LG_1LF0RF_0LD1RB_1LC---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_29 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RG_1LB1LA_0LD1LF_0LE0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD1LG_1RB1RA_0RD1RF_0RE0RB_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_031_30 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0LA_0RE1RG_1LE0LB_---1LG_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD0RA_0LE1LG_1RE0RB_---1RG_0RA0LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_31 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0RD_1RG0LE_1LF0LB_1LD1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0LD_1LG0RE_1RF0RB_1RD1RE_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_32 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0RE_0LB0LE_1RF0LD_1RA0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0LE_0RB0RE_1LF0RD_1LA0LG_1RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_33 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1LE_0LE0LD_0LF0LC_1LA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1RE_0RE0RD_0RF0RC_1RA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_34 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD1RG_1LE0LD_1LA1LF_1LC1LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD1LG_1RE0RD_1RA1RF_1RC1RE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_35 : ~halts (TM_from_str "1RB0RA_1RC0RC_1RD0RF_1LE0RD_1RA0LF_1LE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LC_1LD0LF_1RE0LD_1LA0RF_1RE1LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_36 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD1LD_1LE1LC_1RF1LA_---0RG_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LD_0RD1RD_1RE1RC_1LF1RA_---0LG_1LE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_37 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD---_1LF1LE_1RF0LB_1RA0LG_1RF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LD_1RD---_1RF1RE_1LF0RB_1LA0RG_1LF1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_38 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RE_1LG1LE_0RF0LB_---0LC_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LD_1RD1LE_1RG1RE_0LF0RB_---0RC_1LA1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_39 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LB_1LA1LC_0LG1RF_1RD1RE_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RB_1RA1RC_0RG1LF_1LD1LE_0RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_40 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1LA1LC_1RC0LC_---1RG_1RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1RA1RC_1LC0RC_---1LG_1LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_41 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1LA1LC_1RC0LC_---1RG_1RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1RA1RC_1LC0RC_---1LG_1LD1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_42 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1LE1RD_1RA1LC_1RG1RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1RE1LD_1LA1RC_1LG1LE_---0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_43 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1LF0LC_0LB0RG_1RA0RC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1RF0RC_0RB0LG_1LA0LC_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_44 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RG_0LE0RE_1LA1LC_1RB0LE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0LG_0RE0LE_1RA1RC_1LB0RE_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_45 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RG_0LE1LD_1LA1LC_1RB0LE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0LG_0RE1RD_1RA1RC_1LB0RE_---0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_46 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LA_0LA1LE_0LC0LB_1RG1RC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1RA_0RA1RE_0RC0RB_1LG1LC_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_47 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RG_0LE0RE_1LA1LC_1RB0LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1LG_0RE0LE_1RA1RC_1LB0RE_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_48 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RG_0LE1LD_1LA1LC_1RB0LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1LG_0RE1RD_1RA1RC_1LB0RE_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_49 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0RC_1LE0RD_1RA0LF_1LE1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LF_1LD0LC_1RE0LD_1LA0RF_1RE1LG_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_50 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1LE_1RE0LD_0LF0RA_1LD0LC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1RE_1LE0RD_0RF0LA_1RD0RC_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_51 : ~halts (TM_from_str "1RB0RA_1RC1LB_1RD1RF_1LE0LD_1RA1LD_---0RG_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RB_1LD1LF_1RE0RD_1LA1RD_---0LG_1RG0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_52 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0RF_0LE1LB_0LB1RG_---1RE_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0LF_0RE1RB_0RB1LG_---1LE_0LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_53 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0RF_0LE1LB_0LB1RG_---1RE_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0LF_0RE1RB_0RB1LG_---1LE_0LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_54 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1RG_1LE1RD_1LA0LE_0RE1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD1LG_1RE1LD_1RA0RE_0LE1RB_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_55 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE0RG_0LF0LE_1LB1RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE0LG_0RF0RE_1RB1LA_0RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_56 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE0RG_0LF0LE_1LB1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE0LG_0RF0RE_1RB1LA_0LA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_57 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE0RG_0LF0LE_1LB1RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE0LG_0RF0RE_1RB1LA_0LF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_58 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE0RG_0LF0LE_1LB1RA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE0LG_0RF0RE_1RB1LA_1RF---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_59 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE0RG_0LF0LE_1LB1RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE0LG_0RF0RE_1RB1LA_1LA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_60 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE1RG_0LF0LE_1LB1RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE1LG_0RF0RE_1RB1LA_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_61 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE1RG_0LF0LE_1LB1RA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE1LG_0RF0RE_1RB1LA_1RB---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_62 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RF_1LE1RG_0LF0LE_1LB1RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0LF_1RE1LG_0RF0RE_1RB1LA_1RC---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_63 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD1RE_1LE1RG_1LF1RA_1RB1LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1RG_0LD1LE_1RE1LG_1RF1LA_1LB1RD_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_64 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0RF_1LF1LE_0LA1LC_0RG0LD_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0LF_1RF1RE_0RA1RC_0LG0RD_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_65 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0RE_1LE1RF_1LA0LF_0LE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LA_1LD0LE_1RE1LF_1RA0RF_0RE0LG_0RD---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_66 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0RE_1LE1RG_1LA0LF_0LE1LE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LA_1LD0LE_1RE1LG_1RA0RF_0RE1RE_0RE---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_67 : ~halts (TM_from_str "1RB0RA_1RC1RD_0LC0RD_1RE0LF_1LF0RG_---0LG_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LD_0RC0LD_1LE0RF_1RF0LG_---0RG_1LA1RB") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_68 : ~halts (TM_from_str "1RB0RA_1RC1RD_0LD0RF_1RB0RE_1LC---_0LG0LF_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LD_0RD0LF_1LB0LE_1RC---_0RG0RF_1RA1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_69 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_0RE0LD_1LC1RE_---0RG_0LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD0LF_0LE0RD_1RC1LE_---0LG_0RB1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_70 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_0RE0LD_1LC1RE_---0RG_1LE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD0LF_0LE0RD_1RC1LE_---0LG_1RE1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_71 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RD_0RG0LE_1LF1LA_1RC0LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0LD_0LG0RE_1RF1RA_1LC0RF_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_72 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RG_1LF1LB_1LA0LF_0LE1LD_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0LG_1RF1RB_1RA0RF_0RE1RD_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_73 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD1LD_1RF0LE_0LD0LB_1RF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD1RD_1LF0RE_0RD0RB_1LF0LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_74 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD1RG_0LE1LD_1RA0LF_0RC0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LF_0RD1LG_0RE1RD_1LA0RF_0LC0LA_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_75 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LA_1LE0LE_1LA1LD_1RG1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0RA_1RE0RE_1RA1RD_1LG1RF_---0LC") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_76 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_1LA0LE_0LC0LB_1RD0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0RE_1RA0RE_0RC0RB_1LD0LG_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_031_77 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_1RA1LE_0LF1LF_0RC0LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_1LA1RE_0RF1RF_0LC0RD_---1LF") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_78 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RA1LD_1LE1LC_0RE0RF_0RC1RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LA1RD_1RE1RC_0LE0LF_0LC1LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_79 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RA1LD_1LE1LC_0RF0RF_0RC1RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LA1RD_1RE1RC_0LF0LF_0LC1LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_80 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RA1LD_1LE1LC_1RE0RF_0RC1RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LA1RD_1RE1RC_1LE0LF_0LC1LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_81 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RA1LD_1LE1LC_1RF0RF_0RC1RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LA1RD_1RE1RC_1LF0LF_0LC1LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_82 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1RD_1LE0RG_---0LB_1LG0LA_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0LA_1RF1LD_1RE0LG_---0RB_1RG0RA_1LC1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_83 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LA0LD_1LC0LD_1RG1RF_0LA---_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0LE_1RA0RD_1RC0RD_1LG1LF_0RA---_1LA1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_84 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LA0LD_1LC1RB_1RG1RF_0LA---_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC0LE_1RA0RD_1RC1LB_1LG1LF_0RA---_1LA1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_85 : ~halts (TM_from_str "1RB0RB_0LC1LB_1LD1LA_1RD0RE_0RA1RF_0RG0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC1RB_1RD1RA_1LD0LE_0LA1LF_0LG0RC_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_86 : ~halts (TM_from_str "1RB0RB_0LC1LB_1LD1LA_1RE0RG_---0RF_0RA1RD_0LB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC1RB_1RD1RA_1LE0LG_---0LF_0LA1LD_0RB0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_87 : ~halts (TM_from_str "1RB0RB_0LC1LF_0LD1LC_1RE0LB_1RF---_1RA0RG_0RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC1RF_0RD1RC_1LE0RB_1LF---_1LA0LG_0LF1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_88 : ~halts (TM_from_str "1RB0RB_0LC1LG_1RF0RD_1LE0RF_0LB0LD_1RA---_0RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0RC1RG_1LF0LD_1RE0LF_0RB0RD_1LA---_0LC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_031_89 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1LG_1LE1RG_1LF---_0LA0LF_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1RG_1RE1LG_1RF---_0RA0RF_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_031_90 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RG_1LB---_1LF0LA_1RA0LE_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LG_1RB---_1RF0RA_1LA0RE_1LC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_91 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0RF_1LE0RA_0RG1LF_0LD0LA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RE_1LD0LF_1RE0LA_0LG1RF_0RD0RA_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_92 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0RF_1LE0RA_1RG1LF_0LD0LA_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RE_1LD0LF_1RE0LA_1LG1RF_0RD0RA_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_93 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0RF_1LE0RA_0RF1LF_0LD0LA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0LF_1RE0LA_0LF1RF_0RD0RA_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_94 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0RD_0LE0RG_1LA0LF_1LE0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0LA_1RD0LD_0RE0LG_1RA0RF_1RE0RD_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_95 : ~halts (TM_from_str "1RB0RB_0RC0RE_0RD1LE_1RE1RG_1LF1RA_1LD0LF_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0LE_0LD1RE_1LE1LG_1RF1LA_1RD0RF_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_96 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LC0RD_0LE0LD_1RF0LG_1RB---_1LD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0LE_1RC0LD_0RE0RD_1LF0RG_1LB---_1RD1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_97 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0RG_1LA0LF_---1LC_1LG1LD_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD0LG_1RA0RF_---1RC_1RG1RD_0RA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_98 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD0RE_1LC---_0LF0LE_1RA0LG_1LE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD0LE_1RC---_0RF0RE_1LA0RG_1RE1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_031_99 : ~halts (TM_from_str "1RB0RB_0RC1RA_0RD1RG_1LD1LE_1LF0LE_1LA1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_0LD1LG_1RD1RE_1RF0RE_1RA1LG_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
