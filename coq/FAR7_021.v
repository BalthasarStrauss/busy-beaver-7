(* FAR7_021.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 21/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (13%uint63, 27%uint63); (5%uint63, 15%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (44%uint63, 19%uint63); (45%uint63, 20%uint63); (46%uint63, 21%uint63); (47%uint63, 22%uint63); (5%uint63, 29%uint63); (50%uint63, 28%uint63); (6%uint63, 23%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (51%uint63, 31%uint63); (52%uint63, 32%uint63); (53%uint63, 33%uint63); (54%uint63, 34%uint63); (7%uint63, 9%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (37%uint63, 27%uint63); (60%uint63, 38%uint63); (6%uint63, 35%uint63); (63%uint63, 36%uint63); (40%uint63, 27%uint63); (41%uint63, 27%uint63); (42%uint63, 27%uint63); (43%uint63, 27%uint63); (7%uint63, 14%uint63); (60%uint63, 38%uint63); (5%uint63, 49%uint63); (43%uint63, 27%uint63); (63%uint63, 36%uint63); (5%uint63, 55%uint63); (5%uint63, 56%uint63); (5%uint63, 57%uint63); (5%uint63, 57%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (7%uint63, 30%uint63); (6%uint63, 48%uint63); (5%uint63, 18%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (5%uint63, 29%uint63); (50%uint63, 28%uint63); (50%uint63, 28%uint63); (5%uint63, 18%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 8%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (4%uint63, 19%uint63); (9%uint63, 18%uint63); (4%uint63, 35%uint63); (44%uint63, 20%uint63); (45%uint63, 21%uint63); (46%uint63, 22%uint63); (47%uint63, 23%uint63); (48%uint63, 33%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (24%uint63, 18%uint63); (5%uint63, 28%uint63); (50%uint63, 29%uint63); (51%uint63, 30%uint63); (52%uint63, 31%uint63); (54%uint63, 32%uint63); (4%uint63, 49%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (36%uint63, 18%uint63); (37%uint63, 18%uint63); (38%uint63, 18%uint63); (39%uint63, 18%uint63); (55%uint63, 40%uint63); (61%uint63, 41%uint63); (5%uint63, 42%uint63); (4%uint63, 56%uint63); (4%uint63, 57%uint63); (4%uint63, 58%uint63); (4%uint63, 58%uint63); (39%uint63, 18%uint63); (55%uint63, 40%uint63); (6%uint63, 14%uint63); (61%uint63, 41%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (5%uint63, 53%uint63); (4%uint63, 35%uint63); (4%uint63, 35%uint63); (4%uint63, 35%uint63); (6%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 35%uint63); (5%uint63, 59%uint63); (5%uint63, 60%uint63); (5%uint63, 60%uint63); (6%uint63, 43%uint63); (6%uint63, 43%uint63); (4%uint63, 19%uint63); (48%uint63, 33%uint63); (48%uint63, 33%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 10%uint63); (6%uint63, 22%uint63); (7%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (37%uint63, 24%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (44%uint63, 31%uint63); (45%uint63, 32%uint63); (46%uint63, 33%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (47%uint63, 34%uint63); (47%uint63, 34%uint63); (4%uint63, 17%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (40%uint63, 57%uint63); (41%uint63, 58%uint63); (42%uint63, 59%uint63); (43%uint63, 60%uint63); (14%uint63, 23%uint63); (15%uint63, 23%uint63); (16%uint63, 23%uint63); (19%uint63, 23%uint63); (20%uint63, 23%uint63); (48%uint63, 61%uint63); (49%uint63, 62%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (21%uint63, 23%uint63); (21%uint63, 23%uint63); (4%uint63, 51%uint63); (4%uint63, 52%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (60%uint63, 4%uint63); (62%uint63, 5%uint63); (6%uint63, 21%uint63); (8%uint63, 21%uint63); (62%uint63, 7%uint63); (10%uint63, 21%uint63); (62%uint63, 9%uint63); (11%uint63, 21%uint63); (62%uint63, 12%uint63); (62%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (62%uint63, 16%uint63); (62%uint63, 17%uint63); (18%uint63, 21%uint63); (20%uint63, 21%uint63); (62%uint63, 19%uint63); (20%uint63, 21%uint63); (62%uint63, 19%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (62%uint63, 49%uint63); (62%uint63, 50%uint63); (62%uint63, 51%uint63); (62%uint63, 52%uint63); (62%uint63, 53%uint63); (62%uint63, 57%uint63); (62%uint63, 58%uint63); (62%uint63, 58%uint63); (62%uint63, 54%uint63); (62%uint63, 55%uint63); (62%uint63, 56%uint63); (62%uint63, 56%uint63); (62%uint63, 59%uint63); (38%uint63, 21%uint63); (62%uint63, 61%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (8%uint63, 21%uint63); (8%uint63, 21%uint63); (8%uint63, 21%uint63); (8%uint63, 21%uint63); (8%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (8%uint63, 21%uint63); (8%uint63, 21%uint63); (10%uint63, 21%uint63); (60%uint63, 63%uint63); (10%uint63, 21%uint63); (60%uint63, 63%uint63); (42%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (16%uint63, 21%uint63); (2%uint63, 15%uint63); (18%uint63, 21%uint63); (2%uint63, 17%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (20%uint63, 21%uint63); (2%uint63, 19%uint63); (36%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 30%uint63); (57%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (56%uint63, 21%uint63); (2%uint63, 62%uint63); (58%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 8%uint63); (2%uint63, 63%uint63); (2%uint63, 8%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (16%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (36%uint63, 27%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 46%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (19%uint63, 21%uint63); (2%uint63, 44%uint63); (52%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 44%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 53%uint63); (45%uint63, 21%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (31%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 3%uint63); (7%uint63, 9%uint63); (11%uint63, 4%uint63); (14%uint63, 6%uint63); (8%uint63, 55%uint63); (15%uint63, 10%uint63); (7%uint63, 18%uint63); (7%uint63, 19%uint63); (12%uint63, 16%uint63); (20%uint63, 24%uint63); (34%uint63, 55%uint63); (13%uint63, 55%uint63); (7%uint63, 38%uint63); (42%uint63, 55%uint63); (43%uint63, 55%uint63); (11%uint63, 44%uint63); (7%uint63, 39%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (53%uint63, 55%uint63); (7%uint63, 45%uint63); (7%uint63, 46%uint63); (7%uint63, 48%uint63); (37%uint63, 50%uint63); (17%uint63, 55%uint63); (7%uint63, 52%uint63); (7%uint63, 52%uint63); (21%uint63, 55%uint63); (22%uint63, 55%uint63); (23%uint63, 55%uint63); (11%uint63, 47%uint63); (11%uint63, 49%uint63); (26%uint63, 55%uint63); (7%uint63, 19%uint63); (27%uint63, 55%uint63); (27%uint63, 55%uint63); (53%uint63, 55%uint63); (12%uint63, 62%uint63); (12%uint63, 63%uint63); (53%uint63, 55%uint63); (53%uint63, 55%uint63); (7%uint63, 19%uint63); (7%uint63, 19%uint63); (14%uint63, 54%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (14%uint63, 56%uint63); (12%uint63, 63%uint63); (14%uint63, 57%uint63); (40%uint63, 58%uint63); (53%uint63, 55%uint63); (12%uint63, 63%uint63); (7%uint63, 19%uint63); (15%uint63, 59%uint63); (25%uint63, 16%uint63); (15%uint63, 60%uint63); (15%uint63, 61%uint63); (41%uint63, 58%uint63); (20%uint63, 24%uint63); (20%uint63, 24%uint63); (20%uint63, 24%uint63); (11%uint63, 49%uint63); (11%uint63, 49%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (17%uint63, 3%uint63); (36%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 10%uint63); (33%uint63, 11%uint63); (35%uint63, 12%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (36%uint63, 22%uint63); (56%uint63, 13%uint63); (60%uint63, 14%uint63); (36%uint63, 15%uint63); (36%uint63, 16%uint63); (36%uint63, 18%uint63); (36%uint63, 19%uint63); (8%uint63, 23%uint63); (36%uint63, 30%uint63); (36%uint63, 31%uint63); (49%uint63, 24%uint63); (50%uint63, 25%uint63); (36%uint63, 44%uint63); (35%uint63, 45%uint63); (60%uint63, 26%uint63); (60%uint63, 27%uint63); (36%uint63, 28%uint63); (36%uint63, 29%uint63); (36%uint63, 32%uint63); (36%uint63, 34%uint63); (36%uint63, 52%uint63); (36%uint63, 53%uint63); (36%uint63, 40%uint63); (8%uint63, 20%uint63); (36%uint63, 41%uint63); (8%uint63, 21%uint63); (8%uint63, 37%uint63); (35%uint63, 48%uint63); (50%uint63, 42%uint63); (50%uint63, 43%uint63); (36%uint63, 53%uint63); (36%uint63, 53%uint63); (60%uint63, 46%uint63); (60%uint63, 47%uint63); (36%uint63, 44%uint63); (60%uint63, 14%uint63); (36%uint63, 51%uint63); (36%uint63, 54%uint63); (60%uint63, 14%uint63); (8%uint63, 38%uint63); (8%uint63, 39%uint63); (36%uint63, 34%uint63); (36%uint63, 44%uint63); (36%uint63, 44%uint63); (36%uint63, 34%uint63); (36%uint63, 19%uint63); (8%uint63, 23%uint63); (50%uint63, 61%uint63); (50%uint63, 62%uint63); (50%uint63, 25%uint63); (8%uint63, 23%uint63); (60%uint63, 47%uint63); (60%uint63, 47%uint63); (36%uint63, 19%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (28%uint63, 4%uint63); (53%uint63, 5%uint63); (53%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (29%uint63, 12%uint63); (30%uint63, 13%uint63); (53%uint63, 25%uint63); (6%uint63, 18%uint63); (38%uint63, 14%uint63); (39%uint63, 15%uint63); (60%uint63, 16%uint63); (62%uint63, 17%uint63); (53%uint63, 19%uint63); (53%uint63, 20%uint63); (30%uint63, 51%uint63); (53%uint63, 31%uint63); (53%uint63, 32%uint63); (47%uint63, 23%uint63); (48%uint63, 24%uint63); (39%uint63, 26%uint63); (39%uint63, 27%uint63); (53%uint63, 46%uint63); (62%uint63, 33%uint63); (62%uint63, 34%uint63); (6%uint63, 35%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (53%uint63, 54%uint63); (53%uint63, 55%uint63); (53%uint63, 36%uint63); (53%uint63, 37%uint63); (30%uint63, 52%uint63); (53%uint63, 42%uint63); (53%uint63, 43%uint63); (6%uint63, 18%uint63); (6%uint63, 18%uint63); (48%uint63, 44%uint63); (48%uint63, 45%uint63); (53%uint63, 55%uint63); (53%uint63, 55%uint63); (39%uint63, 49%uint63); (39%uint63, 50%uint63); (53%uint63, 46%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (39%uint63, 15%uint63); (39%uint63, 15%uint63); (6%uint63, 35%uint63); (53%uint63, 46%uint63); (53%uint63, 46%uint63); (48%uint63, 45%uint63); (48%uint63, 45%uint63); (62%uint63, 34%uint63); (39%uint63, 58%uint63); (6%uint63, 35%uint63); (39%uint63, 58%uint63); (6%uint63, 35%uint63); (53%uint63, 37%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 30%uint63); (8%uint63, 33%uint63); (6%uint63, 32%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (5%uint63, 11%uint63); (7%uint63, 32%uint63); (14%uint63, 40%uint63); (16%uint63, 41%uint63); (19%uint63, 42%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (12%uint63, 32%uint63); (5%uint63, 20%uint63); (13%uint63, 32%uint63); (25%uint63, 51%uint63); (26%uint63, 52%uint63); (15%uint63, 32%uint63); (28%uint63, 55%uint63); (5%uint63, 22%uint63); (29%uint63, 56%uint63); (5%uint63, 24%uint63); (29%uint63, 56%uint63); (21%uint63, 32%uint63); (23%uint63, 32%uint63); (5%uint63, 24%uint63); (27%uint63, 32%uint63); (27%uint63, 32%uint63); (34%uint63, 31%uint63); (45%uint63, 60%uint63); (36%uint63, 62%uint63); (34%uint63, 44%uint63); (6%uint63, 35%uint63); (46%uint63, 62%uint63); (38%uint63, 32%uint63); (39%uint63, 42%uint63); (5%uint63, 37%uint63); (43%uint63, 32%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (5%uint63, 49%uint63); (45%uint63, 60%uint63); (6%uint63, 47%uint63); (50%uint63, 32%uint63); (59%uint63, 62%uint63); (27%uint63, 32%uint63); (48%uint63, 55%uint63); (5%uint63, 53%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (54%uint63, 42%uint63); (57%uint63, 32%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (5%uint63, 58%uint63); (48%uint63, 55%uint63); (50%uint63, 32%uint63); (45%uint63, 60%uint63); (45%uint63, 60%uint63); (34%uint63, 63%uint63); (45%uint63, 60%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 33%uint63); (5%uint63, 34%uint63); (8%uint63, 33%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 42%uint63); (13%uint63, 44%uint63); (14%uint63, 45%uint63); (15%uint63, 33%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (21%uint63, 57%uint63); (23%uint63, 58%uint63); (24%uint63, 59%uint63); (22%uint63, 33%uint63); (6%uint63, 26%uint63); (25%uint63, 33%uint63); (27%uint63, 33%uint63); (6%uint63, 28%uint63); (29%uint63, 59%uint63); (6%uint63, 28%uint63); (29%uint63, 59%uint63); (27%uint63, 33%uint63); (37%uint63, 31%uint63); (53%uint63, 39%uint63); (41%uint63, 33%uint63); (32%uint63, 34%uint63); (37%uint63, 35%uint63); (53%uint63, 39%uint63); (54%uint63, 33%uint63); (7%uint63, 38%uint63); (36%uint63, 34%uint63); (53%uint63, 39%uint63); (49%uint63, 33%uint63); (6%uint63, 43%uint63); (37%uint63, 46%uint63); (40%uint63, 45%uint63); (37%uint63, 47%uint63); (37%uint63, 48%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (6%uint63, 56%uint63); (54%uint63, 33%uint63); (49%uint63, 33%uint63); (50%uint63, 34%uint63); (7%uint63, 52%uint63); (6%uint63, 55%uint63); (51%uint63, 45%uint63); (60%uint63, 59%uint63); (37%uint63, 61%uint63); (37%uint63, 62%uint63); (37%uint63, 63%uint63); (27%uint63, 33%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (8%uint63, 32%uint63); (5%uint63, 33%uint63); (10%uint63, 32%uint63); (6%uint63, 7%uint63); (12%uint63, 39%uint63); (6%uint63, 9%uint63); (13%uint63, 40%uint63); (6%uint63, 11%uint63); (14%uint63, 41%uint63); (15%uint63, 32%uint63); (17%uint63, 32%uint63); (18%uint63, 32%uint63); (6%uint63, 16%uint63); (21%uint63, 51%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (22%uint63, 52%uint63); (23%uint63, 53%uint63); (24%uint63, 32%uint63); (26%uint63, 32%uint63); (27%uint63, 32%uint63); (6%uint63, 25%uint63); (29%uint63, 57%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 57%uint63); (27%uint63, 32%uint63); (34%uint63, 31%uint63); (45%uint63, 54%uint63); (36%uint63, 33%uint63); (34%uint63, 44%uint63); (8%uint63, 35%uint63); (43%uint63, 33%uint63); (42%uint63, 32%uint63); (38%uint63, 41%uint63); (49%uint63, 32%uint63); (34%uint63, 59%uint63); (34%uint63, 60%uint63); (34%uint63, 61%uint63); (6%uint63, 37%uint63); (47%uint63, 32%uint63); (45%uint63, 54%uint63); (8%uint63, 46%uint63); (58%uint63, 33%uint63); (6%uint63, 48%uint63); (50%uint63, 41%uint63); (6%uint63, 56%uint63); (49%uint63, 32%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (34%uint63, 61%uint63); (45%uint63, 54%uint63); (27%uint63, 32%uint63); (55%uint63, 53%uint63); (34%uint63, 61%uint63); (63%uint63, 32%uint63); (45%uint63, 54%uint63); (45%uint63, 54%uint63); (45%uint63, 54%uint63); (55%uint63, 53%uint63); (6%uint63, 48%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (48%uint63, 4%uint63); (50%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (50%uint63, 8%uint63); (50%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (50%uint63, 12%uint63); (50%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (50%uint63, 16%uint63); (50%uint63, 18%uint63); (17%uint63, 21%uint63); (50%uint63, 20%uint63); (19%uint63, 21%uint63); (50%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (52%uint63, 62%uint63); (53%uint63, 62%uint63); (54%uint63, 62%uint63); (55%uint63, 62%uint63); (56%uint63, 62%uint63); (58%uint63, 62%uint63); (60%uint63, 62%uint63); (60%uint63, 62%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (50%uint63, 42%uint63); (11%uint63, 21%uint63); (11%uint63, 21%uint63); (50%uint63, 43%uint63); (50%uint63, 51%uint63); (50%uint63, 59%uint63); (50%uint63, 61%uint63); (48%uint63, 4%uint63); (50%uint63, 61%uint63); (48%uint63, 4%uint63); (11%uint63, 21%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (48%uint63, 4%uint63); (19%uint63, 21%uint63); (48%uint63, 4%uint63); (11%uint63, 21%uint63); (48%uint63, 4%uint63); (11%uint63, 21%uint63); (41%uint63, 21%uint63); (50%uint63, 57%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_021_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1LB_0LF1RG_1LA0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1RB_0RF1LG_1RA0RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1RG_0LF0RF_1LA0LB_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1LG_0RF0LF_1RA0RB_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LC_1LE0RE_0LF0RG_1LA0LB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1RC_1RE0LE_0RF0LG_1RA0RB_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LC_1LE0RE_0LF1RG_1LA0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1RC_1RE0LE_0RF1LG_1RA0RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1RF_1LE1RA_1LA0LD_0LB0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1LF_1RE1LA_1RA0RD_0RB0LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1RF_1LE1RA_1LA0LD_0LB0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1LF_1RE1LA_1RA0RD_0RB0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LF_0RE1LB_1LF1RG_1RA0LB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RF_0LE1RB_1RF1LG_1LA0RB_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RF_1LA0LB_0LF0LA_0LD0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LF_1RA0RB_0RF0RA_0RD0LG_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RB_1LE0RA_1RF0LA_1RG1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LB_1RE0LA_1LF0RA_1LG1LA_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0RE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LE_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0RE_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RE_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LE_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RF_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LF_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RF_1LE0RG_0LF0LD_0LA1RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LF_1RE0LG_0RF0RD_0RA1LF_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_15 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1RC0LA_1LD0LF_1LA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LF_1LC0RA_1RD0RF_1RA0LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_16 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RD_0RB---_1LF0RF_0LG0LA_0LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LD_0LB---_1RF0LF_0RG0RA_0RA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_17 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_1LE0LA_0LF1LC_1RG1RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_1RE0RA_0RF1RC_1LG1LA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_18 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RC_1LA0RF_1LC1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA0LC_1RA0LF_1RC1LE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RE_1LA1LB_1LC1RG_1RB0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD0LE_1RA1RB_1RC1LG_1LB0LA_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_20 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RA_1LA0LD_1LC0RA_1RG---_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1LA_1RA0RD_1RC0LA_1LG---_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1RA_0RC1LG_1RD1LA_0LB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RA1LA_0LC1RG_1LD1RA_0RB0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RD_1LA1RF_1LB0LD_0RA1LG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LD_1RA1LF_1RB0RD_0LA1RG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RF_0LA0LA_1LB0LB_1LC1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LF_0RA0RA_1RB0RB_1RC1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RF_0LA0RE_1LB0LB_1LC1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LF_0RA0LE_1RB0RB_1RC1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_25 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_0RE1RA_1LF0RG_1LC0LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_0LE1LA_1RF0LG_1RC0RA_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_26 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RE_1LA0RE_0LF0LD_1LD0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LE_1RA0LE_0RF0RD_1RD0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_27 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LC_1LA0RA_0LF1LD_1RG0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RC_1RA0LA_0RF1RD_1LG0RD_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_28 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD1RD_0RE1LA_1LF0RA_0LA0LF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD1LD_0LE1RA_1RF0LA_0RA0RF_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_29 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA1RA_0RF1LF_0LB0LG_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RA1LA_0LF1RF_0RB0RG_1LD1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_30 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1RE1RG_1LF0RD_1LA0LF_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1LE1LG_1RF0LD_1RA0RF_1RA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_31 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LC_1LC1LD_1RD0RB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RA0RC_1RC1RD_1LD0LB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_32 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LF_1RE0LF_1RC1RD_1RB1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RF_1LE0RF_1LC1LD_1LB1RC_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_33 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LA0LA_1RF1LD_1LE0RB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RA_1RA0RA_1LF1RD_1RE0LB_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_34 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1LF_1RB1LD_1LE0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1RF_1LB1RD_1RE0LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_35 : ~halts (TM_from_str "1RB0LE_0RC1LA_0LD1RF_1LE0RG_1RB0LD_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RA_0RD1LF_1RE0LG_1LB0RD_0LD---_0LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_36 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RA_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LA_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_37 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RG_1LE1LF_0LF1LD_0RC0LA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LG_1RE1RF_0RF1RD_0LC0RA_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_38 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD1RF_1LA0LA_1LA0RG_0RE---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RD_0RD1LF_1RA0RA_1RA0LG_0LE---_0LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_39 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA1RF_1RB0LA_1LB1RG_0RD0RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA1LF_1LB0RA_1RB1LG_0LD0LE_0RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_40 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0RA0LA_1LA0RG_0RE---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LF_0LA0RA_1RA0LG_0LE---_0LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_41 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_1RB0LA_1LB1RG_0RD0RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LF_1LB0RA_1RB1LG_0LD0LE_0RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_42 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RF_1LE0RG_0LA1LD_0RC1RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1LF_1RE0LG_0RA1RD_0LC1LF_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_43 : ~halts (TM_from_str "1RB0LE_0RC1LE_0LD1RC_1LA0RF_1LD0LA_1RD1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RE_0RD1LC_1RA0LF_1RD0RA_1LD1LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_44 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD---_0RA1RD_1LA1RF_1LB0RG_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RE_1RD---_0LA1LD_1RA1LF_1RB0LG_1LD1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_45 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD---_1LB0RF_1LA1RD_1RG1RE_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD---_1RB0LF_1RA1LD_1LG1LE_0LA1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_46 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RG_1RE0LG_1LA0RF_0RD0LA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0LG_1LE0RG_1RA0LF_0LD0RA_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_47 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1LE0LA_0RB0LD_0LG1RF_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD---_1RE0RA_0LB0RD_0RG1LF_1LG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_48 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RF_0RA0RG_1LB0LC_0LA1RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LF_0LA0LG_1RB0RC_0RA1LD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_49 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RF_0RA0RG_1LB1LD_0LA1RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LF_0LA0LG_1RB1RD_0RA1LD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_50 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RF_0RA1RG_1LB0LC_0LA1RD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LF_0LA1LG_1RB0RC_0RA1LD_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_51 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RF_0RA1RG_1LB1LD_0LA1RD_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LF_0LA1LG_1RB1RD_0RA1LD_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_52 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0RA0RF_1LB0RG_0LA1RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0LA0LF_1RB0LG_0RA1LD_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_53 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0RA0RG_1LB0LF_0LA1RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0LA0LG_1RB0RF_0RA1LC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_54 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0RA0RG_1LB1LD_0LA1RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0LA0LG_1RB1RD_0RA1LC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_55 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0RA0RG_1LB1LD_0LA1RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LE_0LA0LG_1RB1RD_0RA1LD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_56 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RE_1LB---_1RF0LF_1LA0RG_0RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LE_1RB---_1LF0RF_1RA0LG_0LD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_57 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0RA_0LF1LA_1LA0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0LA_0RF1RA_1RA0LB_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_58 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0RA_0LF1LA_1LA1RC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0LA_0RF1RA_1RA1LC_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_59 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0RA_1LF1LA_1RA0RF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0LA_1RF1RA_1LA0LF_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_60 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0RE_0LF1LA_1LA0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0LE_0RF1RA_1RA0LB_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_61 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE1LA_0LF1LA_1LA0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE1RA_0RF1RA_1RA0LB_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_62 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE1LA_0LF1LA_1RC0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE1RA_0RF1RA_1LC0LB_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_63 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD1RD_1RE0LF_1LD0RG_0LE1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0LD1LD_1LE0RF_1RD0LG_0RE1RA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_64 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD1RD_1RE0LF_1LD0RG_1RG1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0LD1LD_1LE0RF_1RD0LG_1LG1RA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_65 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD1RD_1RE0LF_1LD1RG_0LE1LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_0LD1LD_1LE0RF_1RD1LG_0RE1RA_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_66 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_1LA0LD_1LD0RA_0LF0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LF_1RA0RD_1RD0LA_0RF0LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_67 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RG_1LA0LD_0RF0RA_0LC---_1RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LG_1RA0RD_0LF0LA_0RC---_1LD1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_68 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RG_1LA0RE_1RF0RA_1LC---_0RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LG_1RA0LE_1LF0LA_1RC---_0LD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_69 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RG_0LA0LF_1RF0LD_1LD0RE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LG_0RA0RF_1LF0RD_1RD0LE_0RB---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_70 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RG_0LA0LF_1RF0LD_1LD0RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LG_0RA0RF_1LF0RD_1RD0LE_1LB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_71 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RB_0LA0RG_1LA0LF_0LB0RA_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LB_0RA0LG_1RA0RF_0RB0LA_1RE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_72 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RG_1LE0RB_1RF0LD_0LB1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LG_1RE0LB_1LF0RD_0RB1RA_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_73 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RG_1LE0RB_1RF0LD_0RC1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LG_1RE0LB_1LF0RD_0LC1RA_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_74 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD---_1LD1LE_0RF1LF_1RF0LG_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD---_1RD1RE_0LF1RF_1LF0RG_0LA0RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_75 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RA_1LE---_1LF0LC_1LG0LC_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0LA_1RE---_1RF0RC_1RG0RC_1RA0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_76 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RG_0RA---_1LF0RB_0LA0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LG_0LA---_1RF0LB_0RA0RE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_77 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RG_0RA1LA_1LF0RB_0LA1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LG_0LA1RA_1RF0LB_0RA1LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_78 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RG_0RD0LE_1LF0RB_0LA0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LG_0LD0RE_1RF0LB_0RA0RE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_79 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RG_1LA1LF_0LF0RA_1RE1LD_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LG_1RA1RF_0RF0LA_1LE1RD_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_80 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0RC_1LA0RF_0LD1RD_0RG0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD0LC_1RA0LF_0RD1LD_0LG0LA_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_81 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LG_0LA0RE_0LF0RA_1LA0LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RG_0RA0LE_0RF0LA_1RA0RD_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_82 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LA_1LA0RE_1RF1RG_1RB0RF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0RA_1RA0LE_1LF1LG_1LB0LF_0RC---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_83 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0RE_1RF0LA_1RB0RF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LG_1RA0LE_1LF0RA_1LB0LF_0RE---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_84 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_1LA0RF_1LD1LE_0RA1RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD---_1RA0LF_1RD1RE_0LA1LG_0LD1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_85 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC0RG_0LC0LF_0LE1LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LA_1LC0LG_0RC0RF_0RE1RE_0LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_86 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC1RG_0LC0LF_0LA1LE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LA_1LC1LG_0RC0RF_0RA1RE_0RB---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_87 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC1RG_0LC0LF_0LA1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LA_1LC1LG_0RC0RF_0RA1RE_1LC---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_88 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_0LD1RC_0LA0LF_0RB1LE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LG_0RD1LC_0RA0RF_0LB1RE_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_89 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1LA1RC_0LA0LF_0RB1LE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LG_1RA1LC_0RA0RF_0LB1RE_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_90 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD1LA_1LE0LC_0LA0RF_0RA1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LE_0RD1RA_1RE0RC_0RA0LF_0LA1LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_91 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RA_0LA1RG_1LA0RF_0LD---_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LA_0RA1LG_1RA0LF_0RD---_1LB0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_92 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_0LA1RG_1LA0RF_0LD---_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LG_0RA1LG_1RA0LF_0RD---_1LB0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_93 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LA1LF_0LD0RA_0LA1LE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LG_0RA1RF_0RD0LA_0RA1RE_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_021_94 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LA_0LA0RD_1LC1LE_---1RG_1LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RA_0RA0LD_1RC1RE_---1LG_1RC0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_95 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LD_1LA0RB_1LD0RB_0LA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0RD_1RA0LB_1RD0LB_0RA1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_021_96 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_1LA0RA_1LA1LC_0RG---_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0RG_1RA0LA_1RA1RC_0LG---_0LA0RD") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_97 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LC_1LE1LA_1RB1LF_0LA0RF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0RC_1RE1RA_1LB1RF_0RA0LF_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_021_98 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RF_0LA0LC_1LC1LD_1RD0RB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LF_0RA0RC_1RC1RD_1LD0LB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_021_99 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_0LA1RC_1LF1LD_0LB0LF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_0RA1LC_1RF1RD_0RB0RF_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
