(* FAR7_025.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 25/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (15%uint63, 3%uint63); (28%uint63, 4%uint63); (29%uint63, 5%uint63); (55%uint63, 6%uint63); (56%uint63, 16%uint63); (48%uint63, 17%uint63); (49%uint63, 18%uint63); (50%uint63, 19%uint63); (14%uint63, 7%uint63); (14%uint63, 8%uint63); (14%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (56%uint63, 27%uint63); (28%uint63, 24%uint63); (28%uint63, 25%uint63); (28%uint63, 26%uint63); (50%uint63, 46%uint63); (50%uint63, 47%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (29%uint63, 33%uint63); (29%uint63, 34%uint63); (29%uint63, 35%uint63); (56%uint63, 51%uint63); (13%uint63, 22%uint63); (13%uint63, 23%uint63); (50%uint63, 52%uint63); (50%uint63, 53%uint63); (50%uint63, 54%uint63); (55%uint63, 38%uint63); (55%uint63, 39%uint63); (55%uint63, 40%uint63); (50%uint63, 47%uint63); (50%uint63, 47%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (14%uint63, 30%uint63); (14%uint63, 31%uint63); (14%uint63, 32%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (28%uint63, 57%uint63); (28%uint63, 58%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (56%uint63, 51%uint63); (28%uint63, 61%uint63); (28%uint63, 62%uint63); (28%uint63, 63%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (50%uint63, 54%uint63); (50%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 34%uint63); (12%uint63, 36%uint63); (12%uint63, 38%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (45%uint63, 4%uint63); (46%uint63, 4%uint63); (47%uint63, 4%uint63); (53%uint63, 4%uint63); (13%uint63, 30%uint63); (55%uint63, 4%uint63); (13%uint63, 31%uint63); (56%uint63, 4%uint63); (13%uint63, 32%uint63); (56%uint63, 4%uint63); (13%uint63, 33%uint63); (13%uint63, 35%uint63); (13%uint63, 37%uint63); (13%uint63, 39%uint63); (13%uint63, 39%uint63); (11%uint63, 49%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (19%uint63, 62%uint63); (12%uint63, 41%uint63); (19%uint63, 62%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 54%uint63); (12%uint63, 44%uint63); (11%uint63, 58%uint63); (11%uint63, 58%uint63); (17%uint63, 63%uint63); (12%uint63, 44%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (20%uint63, 10%uint63); (18%uint63, 48%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (12%uint63, 35%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (45%uint63, 4%uint63); (46%uint63, 4%uint63); (47%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (48%uint63, 4%uint63); (55%uint63, 4%uint63); (56%uint63, 4%uint63); (56%uint63, 4%uint63); (13%uint63, 36%uint63); (13%uint63, 37%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 39%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (11%uint63, 51%uint63); (11%uint63, 54%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (12%uint63, 44%uint63); (11%uint63, 57%uint63); (11%uint63, 57%uint63); (12%uint63, 44%uint63); (17%uint63, 61%uint63); (17%uint63, 62%uint63); (17%uint63, 63%uint63); (18%uint63, 52%uint63); (18%uint63, 53%uint63); (18%uint63, 53%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 48%uint63); (38%uint63, 3%uint63); (5%uint63, 49%uint63); (40%uint63, 6%uint63); (41%uint63, 7%uint63); (10%uint63, 50%uint63); (11%uint63, 51%uint63); (14%uint63, 52%uint63); (15%uint63, 53%uint63); (42%uint63, 8%uint63); (43%uint63, 9%uint63); (16%uint63, 54%uint63); (17%uint63, 55%uint63); (44%uint63, 12%uint63); (45%uint63, 13%uint63); (46%uint63, 18%uint63); (47%uint63, 19%uint63); (20%uint63, 56%uint63); (20%uint63, 56%uint63); (47%uint63, 19%uint63); (43%uint63, 22%uint63); (15%uint63, 53%uint63); (43%uint63, 24%uint63); (15%uint63, 53%uint63); (43%uint63, 28%uint63); (43%uint63, 29%uint63); (43%uint63, 29%uint63); (15%uint63, 53%uint63); (15%uint63, 53%uint63); (41%uint63, 7%uint63); (41%uint63, 7%uint63); (41%uint63, 7%uint63); (41%uint63, 7%uint63); (41%uint63, 7%uint63); (41%uint63, 7%uint63); (57%uint63, 55%uint63); (57%uint63, 55%uint63); (38%uint63, 58%uint63); (41%uint63, 7%uint63); (38%uint63, 59%uint63); (38%uint63, 60%uint63); (38%uint63, 61%uint63); (38%uint63, 62%uint63); (38%uint63, 63%uint63); (38%uint63, 63%uint63); (38%uint63, 63%uint63); (38%uint63, 63%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (47%uint63, 19%uint63); (30%uint63, 49%uint63); (31%uint63, 49%uint63); (32%uint63, 49%uint63); (33%uint63, 49%uint63); (34%uint63, 49%uint63); (35%uint63, 49%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 57%uint63); (39%uint63, 3%uint63); (5%uint63, 59%uint63); (40%uint63, 6%uint63); (42%uint63, 7%uint63); (8%uint63, 61%uint63); (9%uint63, 63%uint63); (44%uint63, 12%uint63); (46%uint63, 13%uint63); (48%uint63, 14%uint63); (50%uint63, 15%uint63); (10%uint63, 63%uint63); (11%uint63, 63%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (55%uint63, 18%uint63); (56%uint63, 19%uint63); (20%uint63, 63%uint63); (20%uint63, 63%uint63); (56%uint63, 19%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (50%uint63, 41%uint63); (9%uint63, 63%uint63); (50%uint63, 43%uint63); (9%uint63, 63%uint63); (50%uint63, 43%uint63); (9%uint63, 63%uint63); (56%uint63, 19%uint63); (45%uint63, 59%uint63); (47%uint63, 59%uint63); (49%uint63, 59%uint63); (51%uint63, 59%uint63); (52%uint63, 59%uint63); (53%uint63, 59%uint63); (54%uint63, 59%uint63); (54%uint63, 59%uint63); (39%uint63, 31%uint63); (39%uint63, 32%uint63); (30%uint63, 63%uint63); (39%uint63, 33%uint63); (30%uint63, 63%uint63); (39%uint63, 34%uint63); (42%uint63, 21%uint63); (39%uint63, 35%uint63); (42%uint63, 22%uint63); (39%uint63, 36%uint63); (42%uint63, 23%uint63); (39%uint63, 37%uint63); (42%uint63, 25%uint63); (42%uint63, 27%uint63); (42%uint63, 29%uint63); (42%uint63, 29%uint63); (39%uint63, 38%uint63); (39%uint63, 38%uint63); (4%uint63, 57%uint63); (24%uint63, 63%uint63); (4%uint63, 57%uint63); (26%uint63, 63%uint63); (4%uint63, 57%uint63); (28%uint63, 63%uint63); (4%uint63, 57%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (15%uint63, 2%uint63); (30%uint63, 3%uint63); (31%uint63, 4%uint63); (35%uint63, 5%uint63); (56%uint63, 7%uint63); (13%uint63, 8%uint63); (57%uint63, 9%uint63); (36%uint63, 17%uint63); (58%uint63, 10%uint63); (58%uint63, 16%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (14%uint63, 49%uint63); (58%uint63, 18%uint63); (30%uint63, 20%uint63); (58%uint63, 18%uint63); (35%uint63, 24%uint63); (31%uint63, 19%uint63); (38%uint63, 59%uint63); (38%uint63, 60%uint63); (38%uint63, 61%uint63); (56%uint63, 52%uint63); (13%uint63, 21%uint63); (13%uint63, 22%uint63); (13%uint63, 23%uint63); (30%uint63, 54%uint63); (30%uint63, 55%uint63); (25%uint63, 49%uint63); (26%uint63, 49%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (27%uint63, 49%uint63); (39%uint63, 49%uint63); (40%uint63, 49%uint63); (41%uint63, 49%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (56%uint63, 52%uint63); (35%uint63, 42%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63); (38%uint63, 61%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (36%uint63, 50%uint63); (30%uint63, 53%uint63); (13%uint63, 46%uint63); (57%uint63, 9%uint63); (31%uint63, 43%uint63); (31%uint63, 19%uint63); (31%uint63, 19%uint63); (47%uint63, 49%uint63); (48%uint63, 49%uint63); (51%uint63, 49%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (30%uint63, 55%uint63); (35%uint63, 42%uint63); (35%uint63, 42%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 3%uint63); (4%uint63, 7%uint63); (10%uint63, 5%uint63); (32%uint63, 9%uint63); (16%uint63, 11%uint63); (8%uint63, 58%uint63); (26%uint63, 12%uint63); (33%uint63, 13%uint63); (42%uint63, 15%uint63); (14%uint63, 62%uint63); (24%uint63, 19%uint63); (37%uint63, 20%uint63); (55%uint63, 23%uint63); (54%uint63, 18%uint63); (39%uint63, 22%uint63); (17%uint63, 62%uint63); (54%uint63, 21%uint63); (55%uint63, 25%uint63); (45%uint63, 28%uint63); (46%uint63, 36%uint63); (55%uint63, 31%uint63); (52%uint63, 38%uint63); (39%uint63, 30%uint63); (27%uint63, 62%uint63); (39%uint63, 41%uint63); (29%uint63, 58%uint63); (54%uint63, 40%uint63); (63%uint63, 53%uint63); (33%uint63, 56%uint63); (52%uint63, 59%uint63); (39%uint63, 48%uint63); (32%uint63, 34%uint63); (32%uint63, 35%uint63); (42%uint63, 43%uint63); (42%uint63, 44%uint63); (24%uint63, 61%uint63); (14%uint63, 62%uint63); (24%uint63, 61%uint63); (14%uint63, 62%uint63); (55%uint63, 31%uint63); (52%uint63, 59%uint63); (50%uint63, 58%uint63); (39%uint63, 22%uint63); (39%uint63, 22%uint63); (49%uint63, 62%uint63); (47%uint63, 62%uint63); (54%uint63, 51%uint63); (52%uint63, 59%uint63); (54%uint63, 40%uint63); (33%uint63, 56%uint63); (55%uint63, 31%uint63); (60%uint63, 62%uint63); (63%uint63, 53%uint63); (32%uint63, 35%uint63); (57%uint63, 58%uint63); (55%uint63, 23%uint63); (33%uint63, 56%uint63); (26%uint63, 12%uint63); (24%uint63, 61%uint63); (54%uint63, 51%uint63); (45%uint63, 28%uint63); (26%uint63, 12%uint63); (49%uint63, 62%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (30%uint63, 21%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (31%uint63, 24%uint63); (22%uint63, 29%uint63); (32%uint63, 27%uint63); (33%uint63, 28%uint63); (23%uint63, 29%uint63); (41%uint63, 39%uint63); (42%uint63, 40%uint63); (25%uint63, 29%uint63); (26%uint63, 29%uint63); (13%uint63, 34%uint63); (30%uint63, 53%uint63); (30%uint63, 54%uint63); (30%uint63, 55%uint63); (30%uint63, 56%uint63); (14%uint63, 43%uint63); (63%uint63, 47%uint63); (63%uint63, 48%uint63); (63%uint63, 61%uint63); (63%uint63, 61%uint63); (35%uint63, 29%uint63); (36%uint63, 29%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (15%uint63, 59%uint63); (20%uint63, 10%uint63); (17%uint63, 46%uint63); (18%uint63, 60%uint63); (37%uint63, 29%uint63); (38%uint63, 29%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (22%uint63, 29%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (16%uint63, 45%uint63); (19%uint63, 44%uint63); (38%uint63, 29%uint63); (22%uint63, 29%uint63); (30%uint63, 62%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 7%uint63); (4%uint63, 15%uint63); (5%uint63, 21%uint63); (6%uint63, 23%uint63); (16%uint63, 11%uint63); (9%uint63, 28%uint63); (8%uint63, 25%uint63); (19%uint63, 13%uint63); (10%uint63, 51%uint63); (14%uint63, 60%uint63); (12%uint63, 54%uint63); (24%uint63, 58%uint63); (17%uint63, 54%uint63); (20%uint63, 60%uint63); (18%uint63, 59%uint63); (35%uint63, 15%uint63); (26%uint63, 62%uint63); (19%uint63, 22%uint63); (36%uint63, 15%uint63); (29%uint63, 60%uint63); (40%uint63, 21%uint63); (30%uint63, 54%uint63); (27%uint63, 59%uint63); (37%uint63, 15%uint63); (44%uint63, 21%uint63); (41%uint63, 15%uint63); (19%uint63, 39%uint63); (31%uint63, 59%uint63); (43%uint63, 60%uint63); (45%uint63, 62%uint63); (19%uint63, 42%uint63); (47%uint63, 28%uint63); (48%uint63, 28%uint63); (49%uint63, 28%uint63); (32%uint63, 23%uint63); (33%uint63, 23%uint63); (34%uint63, 23%uint63); (53%uint63, 28%uint63); (46%uint63, 54%uint63); (16%uint63, 11%uint63); (38%uint63, 23%uint63); (50%uint63, 54%uint63); (43%uint63, 60%uint63); (16%uint63, 11%uint63); (55%uint63, 15%uint63); (57%uint63, 62%uint63); (10%uint63, 51%uint63); (10%uint63, 51%uint63); (10%uint63, 51%uint63); (63%uint63, 62%uint63); (56%uint63, 59%uint63); (53%uint63, 28%uint63); (10%uint63, 51%uint63); (44%uint63, 21%uint63); (52%uint63, 23%uint63); (19%uint63, 42%uint63); (55%uint63, 15%uint63); (61%uint63, 54%uint63); (44%uint63, 21%uint63); (56%uint63, 59%uint63); (26%uint63, 62%uint63); (61%uint63, 54%uint63); (55%uint63, 15%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 52%uint63); (45%uint63, 21%uint63); (2%uint63, 52%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (38%uint63, 21%uint63); (2%uint63, 51%uint63); (40%uint63, 21%uint63); (2%uint63, 51%uint63); (40%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 29%uint63); (22%uint63, 5%uint63); (6%uint63, 31%uint63); (7%uint63, 33%uint63); (51%uint63, 8%uint63); (52%uint63, 11%uint63); (9%uint63, 58%uint63); (53%uint63, 12%uint63); (54%uint63, 14%uint63); (10%uint63, 62%uint63); (13%uint63, 62%uint63); (55%uint63, 15%uint63); (16%uint63, 62%uint63); (17%uint63, 62%uint63); (56%uint63, 18%uint63); (57%uint63, 19%uint63); (20%uint63, 62%uint63); (20%uint63, 62%uint63); (57%uint63, 19%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (36%uint63, 26%uint63); (38%uint63, 27%uint63); (40%uint63, 28%uint63); (7%uint63, 33%uint63); (7%uint63, 33%uint63); (7%uint63, 33%uint63); (23%uint63, 29%uint63); (7%uint63, 33%uint63); (24%uint63, 29%uint63); (7%uint63, 33%uint63); (25%uint63, 29%uint63); (7%uint63, 33%uint63); (7%uint63, 33%uint63); (21%uint63, 4%uint63); (61%uint63, 58%uint63); (21%uint63, 4%uint63); (63%uint63, 58%uint63); (21%uint63, 4%uint63); (63%uint63, 58%uint63); (21%uint63, 4%uint63); (63%uint63, 58%uint63); (21%uint63, 4%uint63); (63%uint63, 58%uint63); (21%uint63, 4%uint63); (17%uint63, 62%uint63); (21%uint63, 4%uint63); (17%uint63, 62%uint63); (63%uint63, 58%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (21%uint63, 4%uint63); (59%uint63, 29%uint63); (40%uint63, 30%uint63); (40%uint63, 32%uint63); (53%uint63, 12%uint63); (60%uint63, 29%uint63); (53%uint63, 12%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RG_0LE1RF_1RC0LD_1LG---_1RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LG_0RE1LF_1LC0RD_1RG---_1LB0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LA_0RE0RF_1LF0RC_0LA0LF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1RA_0LE0LF_1RF0LC_0RA0RF_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_02 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0RG_1RE1LD_1LF0RA_1LA0LE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RB0LC_0LD0LG_1LE1RD_1RF0LA_1RA0RE_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE1RA_1LA0LF_1LD0LG_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE1LA_1RA0RF_1RD0RG_1LA1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE1RA_1LA1LD_1LD0LG_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE1LA_1RA1RD_1RD0RG_1LA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE1RA_1LE0LF_1LD0LG_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE1LA_1RE0RF_1RD0RG_1LA1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0RG_0RE0RA_1LF0LD_1LA1LE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0LG_0LE0LA_1RF0RD_1RA1RE_---1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_07 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RD_1RE1RA_1LA0RG_0LC1LF_0RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC---_1RD0LD_1LE1LA_1RA0LG_0RC1RF_0LD0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_08 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RD_1RE1RA_1LA0RG_0LC1LF_0RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC---_1RD0LD_1LE1LA_1RA0LG_0RC1RF_0LD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_09 : ~halts (TM_from_str "1RB0LF_0LC0LA_0RE1RD_1RC0LG_1LF0RA_0LA0LE_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0RA_0LE1LD_1LC0RG_1RF0LA_0RA0RE_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_10 : ~halts (TM_from_str "1RB0LF_0LC0LB_1RA0RD_1RE---_1LA0RG_1LB1RF_0RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0RB_1LA0LD_1LE---_1RA0LG_1RB1LF_0LE0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_11 : ~halts (TM_from_str "1RB0LF_0LC0LE_0LA1RD_0RE0RA_1RC1LA_1LB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0RE_0RA1LD_0LE0LA_1LC1RA_1RB0LG_0LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1RD_0RB---_1LF0RC_0LG0LE_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1LD_0LB---_1RF0LC_0RG0RE_0LA0RB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_025_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1RD_0RB---_1LF0RC_0LG0LE_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1LD_0LB---_1RF0LC_0RG0RE_1LD0RB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_14 : ~halts (TM_from_str "1RB0LF_0LC0RC_---0RD_1RE0RF_1LA0RA_1LE1RG_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LC_---0LD_1LE0LF_1RA0LA_1RE1LG_0RD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_15 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE1RD_0RB0RG_1LA0LE_1RG0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE1LD_0LB0LG_1RA0RE_1LG0RB_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_16 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LG0RD_0RE---_0RF1RA_1LE1LB_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RG0LD_0LE---_0LF1LA_1RE1RB_1RA0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LD1LA_0RE0LA_1RF0RG_1LC1LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RD1RA_0LE0RA_1LF0LG_1RC1RB_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LD1LC_1RA1LE_1RE0RF_0RG1RD_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RD1RC_1LA1RE_1LE0LF_0LG1LD_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_19 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_1RE1RA_0RF1RG_1LB1RF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_1LE1LA_0LF1LG_1RB1LF_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_20 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LB_1RE0RA_---1RA_1LC0RG_1RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RB_1LE0LA_---1LA_1RC0LG_1LF0LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_21 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RE1RD_1RA---_1RF0LG_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LE1LD_1LA---_1LF0RG_0RA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_22 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RC0RF_0LA0LD_0RB0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LC0LF_0RA0RD_0LB0LG_1RB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_23 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD0RC_1LA1LB_0RG0RF_1LC1RB_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RD0LC_1RA1RB_0LG0LF_1RC1LB_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_24 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LD1LC_0LE1LB_1RA0RE_0RG1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RD1RC_0RE1RB_1LA0LE_0LG1LE_---0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_25 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RD1RC_0LE1RG_1LF0RC_1RB0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LD1LC_0RE1LG_1RF0LC_1LB0RE_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_26 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LE0RD_0RE---_1RF1LE_1RG0LB_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RE0LD_0LE---_1LF1RE_1LG0RB_1LC1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_27 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_0LE1RG_1LA0LA_1LA0RC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_0RE1LG_1RA0RA_1RA0LC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_28 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LE1RG_0RA0LA_1LA0RC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RE1LG_0LA0RA_1RA0LC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_29 : ~halts (TM_from_str "1RB0LF_0LC1RA_0LF1RD_1RE---_0RB1RG_0LG0RC_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LA_0RF1LD_1LE---_0LB1LG_0RG0LC_1RA1RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_30 : ~halts (TM_from_str "1RB0LF_0LC1RA_0RF1RD_1RE---_1LA1RC_0RE1LG_0LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LA_0LF1LD_1LE---_1RA1LC_0LE1RG_0RB0RA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_31 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG0RD_1RE0LC_1LA0RA_0LE1LE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG0LD_1LE0RC_1RA0LA_0RE1RE_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_32 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG0RD_1RE1LD_1LA0RA_0LE1LE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG0LD_1LE1RD_1RA0LA_0RE1RE_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_33 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG0RD_1RE1LD_1LA0RA_0LE1LE_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LC_1LG0LD_1LE1RD_1RA0LA_0RE1RE_1RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_34 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG0RD_1RE1RE_1LA0RA_0LE1LE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LC_1LG0LD_1LE1LE_1RA0LA_0RE1RE_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_35 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA0RD_0RE1RB_1RC0LA_0LC0LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0RC1LG_1RA0LD_0LE1LB_1LC0RA_0RC0RA_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_36 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1LE0RA_1LF0LC_0LA1LE_1RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1RE0LA_1RF0RC_0RA1RE_1LD1RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_37 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1RE0RF_1LF1RB_1RG1LG_0LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RA_1LE0LF_1RF1LB_1LG1RG_0RE1LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_38 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LD_0RE1RG_1LE1RF_1RB1LG_0LA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RD_0LE1LG_1RE1LF_1LB1RG_0RA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_39 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RB_1RE0LA_0RF1RD_1LG1LD_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LB_1LE0RA_0LF1LD_1RG1RD_0RA0RG") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_40 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1RE0LE_0LA1LE_1LE0LG_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_1LE0RE_0RA1RE_1RE0RG_1LG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_41 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1RE1LF_1LA1RA_0LG0LA_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_1LE1RF_1RA1LA_0RG0RA_1LB1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_42 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LD0LA_1RA0LA_1RD0LG_0LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RD0RA_1LA0RA_1LD0RG_0RA0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_43 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LD0LA_1RA0LA_1RD0LG_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RD0RA_1LA0RA_1LD0RG_1RC0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_44 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RF_1RE0LA_1LD1RD_0LE0LG_0LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LF_1LE0RA_1RD1LD_0RE0RG_0RA0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_45 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1RE0RD_1LC0LA_0LG1LE_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1LE0LD_1RC0RA_0RG1RE_1LA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_46 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1LE1RA_0LA0RA_0LC0LD_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1RE1LA_0RA0LA_0RC0RD_0LE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_47 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1LE1RD_0LA1RA_1LC0LD_0RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1RE1LD_0RA1LA_1RC0RD_0LE0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_48 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1LE1RD_0LA1RA_1LC0LD_0RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1RE1LD_0RA1LA_1RC0RD_0LE1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_49 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RF_1LE0RG_0RF0LE_1LG0RA_0LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LF_1RE0LG_0LF0RE_1RG0LA_0RA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_50 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_1LE0RG_1LF1LE_0LA0RA_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LG_1RE0LG_1RF1RE_0RA0LA_1LF0LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_51 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE0RG_1LC0LC_1RB1LE_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE0LG_1RC0RC_1LB1RE_0RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_52 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE0RG_1LC0LC_1RB1LE_0LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE0LG_1RC0RC_1LB1RE_0RC0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_53 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LF_1RE0RA_1LF0RG_0LA1LF_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RF_1LE0LA_1RF0LG_0RA1RF_0RB0LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_54 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LF_1RE0RA_1LF0RG_0LA1LF_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RF_1LE0LA_1RF0LG_0RA1RF_1LD0LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_55 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE0RG_0LA0LF_0LD0RF_1RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE0LG_0RA0RF_0RD0LF_1LC1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_56 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE0RG_0LA0LF_0LD1LE_1RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE0LG_0RA0RF_0RD1RE_1LC1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_57 : ~halts (TM_from_str "1RB0LF_0RC0LC_0RD0RG_1RE1LB_1RF0RE_1LA0LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RC_0LD0LG_1LE1RB_1LF0LE_1RA0RA_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_58 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB1RE_0RG1RA_0LA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB1LE_0LG1LA_0RA0RD_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_59 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0RA_1RE0LB_0RF---_1LG0LD_0LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0LA_1LE0RB_0LF---_1RG0RD_0RA1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_60 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LG_1LB1RG_0LA0RE_1RD0RD_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RG_1RB1LG_0RA0LE_1LD0LD_1RE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_61 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_0RE0RB_1LF0RG_1LB0LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_0LE0LB_1RF0LG_1RB0RA_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_62 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0RC_1LE0RG_1LA1LD_0LA1LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0LC_1RE0LG_1RA1RD_0RA1RF_---1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_63 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RD_0LE0RG_1LA0LE_1RB0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LD_0RE0LG_1RA0RE_1LB0RD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_64 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RD_0LE0RG_1LA0LE_1RB0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LD_0RE0LG_1RA0RE_1LB0RD_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_65 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RD_0LE1RF_1LA0LE_0LE0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LD_0RE1LF_1RA0RE_0RE0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_025_66 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LE_1LE0RG_1RA1LF_0LE0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RE_1RE0LG_1LA1RF_0RE0RB_0RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_67 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_1RE---_1LA0LB_0LC1LF_0RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_1LE---_1RA0RB_0RC1RF_0LF0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_68 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_1RE---_1LA0LB_0LC1LF_0RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_1LE---_1RA0RB_0RC1RF_0LF0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_69 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_1RE---_1LA0LB_0LC1LF_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_1LE---_1RA0RB_0RC1RF_1LD0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_70 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LG_1RE---_1LA0LB_0LC1LF_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RG_1LE---_1RA0RB_0RC1RF_1LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_71 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RE_1RE---_1LF0RA_1LG1LA_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LE_1LE---_1RF0LA_1RG1RA_1LA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_72 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RD_1RE0LG_---1RF_0RG0RA_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LD_1LE0RG_---1LF_0LG0LA_1RC1RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_73 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_0LE0LB_1RA1LF_1RC0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_0RE0RB_1LA1RF_1LC0RD_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_74 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RB_1LE1LD_1LB0LE_---1RG_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LB_1RE1RD_1RB0RE_---1LG_1LC1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_025_75 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LA_1RE0LA_1LF0RD_0LC0LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1RA_1LE0RA_1RF0LD_0RC0RE_1LC---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_76 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RA_1LE0LD_1LC1LF_0LA0RA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LA_1RE0RD_1RC1RF_0RA0LA_0RD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_025_77 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RA_1LE0LD_1LC1LF_0LA0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LA_1RE0RD_1RC1RF_0RA0LA_1RC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_78 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0RB_1RD1RE_1LA0LE_1RF1LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0LB_1LD1LE_1RA0RE_1LF1RC_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_79 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD---_0RE1RG_1LF1RF_1RD0LG_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD---_0LE1LG_1RF1LF_1LD0RG_1RA0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_80 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RC_1RE0RB_1LA0LA_0LA0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LC_1LE0LB_1RA0RA_0RA0RD_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_81 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD0LC_1RE0RG_1RF0RC_1LB1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD0RC_1LE0LG_1LF0LC_1RB1RF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_82 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_0LB0RG_1LF1LD_1LA1LE_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD---_0RB0LG_1RF1RD_1RA1RE_1LA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_83 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD---_1RE0RE_1LA0LA_0LA0LD_0LB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD---_1LE0LE_1RA0RA_0RA0RD_0RB0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_025_84 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD---_1RE0RE_1LA0LA_0LA0LD_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD---_1LE0LE_1RA0RA_0RA0RD_1LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_85 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1LD1LE_0RB0RE_0LA1LA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0LG_1RD1RE_0LB0LE_0RA1RA_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_86 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1LD1LE_0RB0RE_0LA1LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0LG_1RD1RE_0LB0LE_0RA1RA_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_87 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1LD1LE_0RB0RE_0LA1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0LG_1RD1RE_0LB0LE_0RA1RA_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_88 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RE_0LC---_1LF0RB_0LG1LE_1LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LE_0RC---_1RF0LB_0RG1RE_1RA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_89 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1LA_1RE1RG_1LF0RB_0LA1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1RA_1LE1LG_1RF0LB_0RA1RE_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_90 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RE_0RE0RA_1RF0LG_1LA0LD_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LE_0LE0LA_1LF0RG_1RA0RD_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_91 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RE_0RE0RA_1RF0LG_1LA0LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LE_0LE0LA_1LF0RG_1RA0RD_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_92 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RE_0RE0RA_1RF1LG_1LA0LD_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LE_0LE0LA_1LF1RG_1RA0RD_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_93 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RE_0RE0RA_1RF1LG_1LA0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LE_0LE0LA_1LF1RG_1RA0RD_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_94 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RG_0RE0RA_1RF---_1LA0LD_1RF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LG_0LE0LA_1LF---_1RA0RD_1LF0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_95 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RG_0RE0RA_1RF---_1LA0LD_1RF1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LG_0LE0LA_1LF---_1RA0RD_1LF1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_96 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RG_0RE0RA_1RF---_1LA0LD_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LG_0LE0LA_1LF---_1RA0RD_1LF1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_97 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RG_1LE0RB_0LA0LF_0RC1RC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LG_1RE0LB_0RA0RF_0LC1LC_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_98 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RG_1RC1LE_0LA0LF_1LE0RB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LG_1LC1RE_0RA0RF_1RE0LB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_025_99 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_0RE---_0LA0LF_1LE0RB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LG_0LE---_0RA0RF_1RE0LB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
