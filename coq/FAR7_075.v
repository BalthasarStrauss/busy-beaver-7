(* FAR7_075.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 75/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 30%uint63); (13%uint63, 3%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (16%uint63, 47%uint63); (17%uint63, 34%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (22%uint63, 42%uint63); (24%uint63, 43%uint63); (25%uint63, 44%uint63); (25%uint63, 44%uint63); (13%uint63, 4%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (13%uint63, 6%uint63); (23%uint63, 47%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (26%uint63, 47%uint63); (27%uint63, 47%uint63); (28%uint63, 47%uint63); (13%uint63, 9%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (13%uint63, 12%uint63); (13%uint63, 12%uint63); (33%uint63, 30%uint63); (35%uint63, 30%uint63); (36%uint63, 30%uint63); (61%uint63, 48%uint63); (39%uint63, 30%uint63); (62%uint63, 49%uint63); (63%uint63, 50%uint63); (40%uint63, 30%uint63); (41%uint63, 30%uint63); (63%uint63, 51%uint63); (63%uint63, 52%uint63); (63%uint63, 53%uint63); (45%uint63, 30%uint63); (46%uint63, 30%uint63); (46%uint63, 30%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (21%uint63, 38%uint63); (21%uint63, 38%uint63); (13%uint63, 55%uint63); (13%uint63, 56%uint63); (13%uint63, 57%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 30%uint63); (21%uint63, 3%uint63); (13%uint63, 31%uint63); (14%uint63, 32%uint63); (22%uint63, 47%uint63); (15%uint63, 34%uint63); (16%uint63, 38%uint63); (17%uint63, 39%uint63); (18%uint63, 42%uint63); (19%uint63, 43%uint63); (20%uint63, 44%uint63); (20%uint63, 44%uint63); (23%uint63, 47%uint63); (24%uint63, 47%uint63); (25%uint63, 47%uint63); (26%uint63, 47%uint63); (27%uint63, 47%uint63); (28%uint63, 47%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (21%uint63, 4%uint63); (21%uint63, 6%uint63); (21%uint63, 7%uint63); (21%uint63, 8%uint63); (21%uint63, 9%uint63); (21%uint63, 10%uint63); (21%uint63, 11%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (33%uint63, 30%uint63); (35%uint63, 30%uint63); (36%uint63, 30%uint63); (63%uint63, 48%uint63); (37%uint63, 30%uint63); (63%uint63, 49%uint63); (63%uint63, 50%uint63); (63%uint63, 51%uint63); (40%uint63, 30%uint63); (41%uint63, 30%uint63); (63%uint63, 52%uint63); (63%uint63, 53%uint63); (45%uint63, 30%uint63); (46%uint63, 30%uint63); (46%uint63, 30%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (13%uint63, 31%uint63); (15%uint63, 34%uint63); (15%uint63, 34%uint63); (15%uint63, 34%uint63); (15%uint63, 34%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (15%uint63, 34%uint63); (15%uint63, 34%uint63); (21%uint63, 55%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (19%uint63, 7%uint63); (3%uint63, 13%uint63); (24%uint63, 8%uint63); (28%uint63, 18%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (4%uint63, 14%uint63); (17%uint63, 5%uint63); (3%uint63, 20%uint63); (3%uint63, 23%uint63); (3%uint63, 27%uint63); (28%uint63, 26%uint63); (3%uint63, 35%uint63); (4%uint63, 21%uint63); (29%uint63, 5%uint63); (30%uint63, 5%uint63); (4%uint63, 22%uint63); (3%uint63, 38%uint63); (31%uint63, 5%uint63); (28%uint63, 34%uint63); (4%uint63, 25%uint63); (3%uint63, 45%uint63); (3%uint63, 54%uint63); (3%uint63, 56%uint63); (3%uint63, 59%uint63); (3%uint63, 55%uint63); (3%uint63, 57%uint63); (28%uint63, 34%uint63); (4%uint63, 36%uint63); (32%uint63, 5%uint63); (3%uint63, 60%uint63); (4%uint63, 39%uint63); (33%uint63, 5%uint63); (49%uint63, 5%uint63); (49%uint63, 5%uint63); (50%uint63, 18%uint63); (51%uint63, 18%uint63); (52%uint63, 18%uint63); (4%uint63, 48%uint63); (53%uint63, 18%uint63); (53%uint63, 18%uint63); (37%uint63, 5%uint63); (3%uint63, 59%uint63); (3%uint63, 45%uint63); (3%uint63, 45%uint63); (3%uint63, 45%uint63); (3%uint63, 45%uint63); (4%uint63, 25%uint63); (4%uint63, 40%uint63); (4%uint63, 25%uint63); (4%uint63, 41%uint63); (3%uint63, 60%uint63); (4%uint63, 25%uint63); (4%uint63, 41%uint63); (24%uint63, 42%uint63); (24%uint63, 43%uint63); (24%uint63, 44%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (45%uint63, 22%uint63); (46%uint63, 23%uint63); (47%uint63, 24%uint63); (48%uint63, 25%uint63); (49%uint63, 26%uint63); (50%uint63, 27%uint63); (51%uint63, 28%uint63); (52%uint63, 29%uint63); (52%uint63, 29%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 38%uint63); (53%uint63, 21%uint63); (2%uint63, 40%uint63); (54%uint63, 21%uint63); (2%uint63, 42%uint63); (54%uint63, 21%uint63); (2%uint63, 42%uint63); (19%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (45%uint63, 24%uint63); (47%uint63, 25%uint63); (48%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 31%uint63); (2%uint63, 61%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 32%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (60%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 55%uint63); (62%uint63, 21%uint63); (2%uint63, 57%uint63); (62%uint63, 21%uint63); (2%uint63, 57%uint63); (53%uint63, 21%uint63); (2%uint63, 41%uint63); (54%uint63, 21%uint63); (2%uint63, 41%uint63); (56%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (43%uint63, 25%uint63); (51%uint63, 26%uint63); (53%uint63, 27%uint63); (55%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (38%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 40%uint63); (2%uint63, 31%uint63); (60%uint63, 21%uint63); (2%uint63, 32%uint63); (62%uint63, 21%uint63); (2%uint63, 33%uint63); (62%uint63, 21%uint63); (2%uint63, 49%uint63); (62%uint63, 21%uint63); (2%uint63, 49%uint63); (62%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 34%uint63); (2%uint63, 44%uint63); (2%uint63, 35%uint63); (2%uint63, 46%uint63); (2%uint63, 36%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (2%uint63, 36%uint63); (45%uint63, 21%uint63); (2%uint63, 59%uint63); (47%uint63, 21%uint63); (2%uint63, 61%uint63); (47%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (43%uint63, 27%uint63); (44%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (19%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 58%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (30%uint63, 21%uint63); (2%uint63, 42%uint63); (31%uint63, 21%uint63); (2%uint63, 42%uint63); (32%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (57%uint63, 22%uint63); (58%uint63, 23%uint63); (59%uint63, 24%uint63); (60%uint63, 25%uint63); (61%uint63, 26%uint63); (62%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 17%uint63); (2%uint63, 17%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 54%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63); (2%uint63, 51%uint63); (2%uint63, 56%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 56%uint63); (2%uint63, 53%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (31%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (39%uint63, 21%uint63); (2%uint63, 58%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (44%uint63, 21%uint63); (2%uint63, 62%uint63); (46%uint63, 21%uint63); (2%uint63, 62%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 12%uint63); (7%uint63, 17%uint63); (10%uint63, 14%uint63); (9%uint63, 20%uint63); (21%uint63, 5%uint63); (18%uint63, 22%uint63); (11%uint63, 45%uint63); (29%uint63, 30%uint63); (25%uint63, 8%uint63); (37%uint63, 38%uint63); (13%uint63, 33%uint63); (19%uint63, 44%uint63); (58%uint63, 17%uint63); (16%uint63, 45%uint63); (55%uint63, 38%uint63); (26%uint63, 33%uint63); (53%uint63, 23%uint63); (25%uint63, 15%uint63); (39%uint63, 33%uint63); (21%uint63, 24%uint63); (58%uint63, 17%uint63); (31%uint63, 45%uint63); (9%uint63, 52%uint63); (21%uint63, 27%uint63); (51%uint63, 44%uint63); (9%uint63, 62%uint63); (46%uint63, 44%uint63); (53%uint63, 32%uint63); (58%uint63, 17%uint63); (37%uint63, 38%uint63); (42%uint63, 45%uint63); (28%uint63, 56%uint63); (43%uint63, 45%uint63); (41%uint63, 45%uint63); (55%uint63, 38%uint63); (53%uint63, 34%uint63); (58%uint63, 17%uint63); (51%uint63, 44%uint63); (36%uint63, 45%uint63); (55%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (58%uint63, 17%uint63); (50%uint63, 33%uint63); (25%uint63, 40%uint63); (46%uint63, 44%uint63); (61%uint63, 45%uint63); (60%uint63, 45%uint63); (51%uint63, 44%uint63); (25%uint63, 35%uint63); (39%uint63, 33%uint63); (21%uint63, 59%uint63); (55%uint63, 38%uint63); (53%uint63, 49%uint63); (47%uint63, 56%uint63); (61%uint63, 45%uint63); (18%uint63, 22%uint63); (9%uint63, 62%uint63); (37%uint63, 38%uint63); (55%uint63, 38%uint63); (39%uint63, 33%uint63); (9%uint63, 62%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (17%uint63, 14%uint63); (38%uint63, 15%uint63); (39%uint63, 16%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (40%uint63, 18%uint63); (41%uint63, 22%uint63); (42%uint63, 24%uint63); (43%uint63, 25%uint63); (44%uint63, 30%uint63); (45%uint63, 35%uint63); (45%uint63, 35%uint63); (21%uint63, 54%uint63); (17%uint63, 19%uint63); (17%uint63, 20%uint63); (5%uint63, 7%uint63); (17%uint63, 23%uint63); (26%uint63, 54%uint63); (27%uint63, 54%uint63); (5%uint63, 8%uint63); (17%uint63, 28%uint63); (29%uint63, 54%uint63); (17%uint63, 31%uint63); (17%uint63, 32%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (34%uint63, 54%uint63); (5%uint63, 11%uint63); (17%uint63, 33%uint63); (36%uint63, 54%uint63); (37%uint63, 54%uint63); (37%uint63, 54%uint63); (5%uint63, 12%uint63); (17%uint63, 33%uint63); (5%uint63, 13%uint63); (5%uint63, 13%uint63); (5%uint63, 46%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (5%uint63, 47%uint63); (52%uint63, 16%uint63); (53%uint63, 16%uint63); (55%uint63, 16%uint63); (56%uint63, 16%uint63); (58%uint63, 16%uint63); (59%uint63, 16%uint63); (5%uint63, 48%uint63); (5%uint63, 49%uint63); (21%uint63, 60%uint63); (5%uint63, 50%uint63); (5%uint63, 51%uint63); (59%uint63, 16%uint63); (5%uint63, 57%uint63); (5%uint63, 57%uint63); (21%uint63, 61%uint63); (21%uint63, 62%uint63); (21%uint63, 63%uint63); (21%uint63, 63%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (23%uint63, 3%uint63); (6%uint63, 22%uint63); (28%uint63, 5%uint63); (8%uint63, 24%uint63); (50%uint63, 7%uint63); (10%uint63, 34%uint63); (55%uint63, 9%uint63); (12%uint63, 37%uint63); (57%uint63, 11%uint63); (14%uint63, 40%uint63); (57%uint63, 13%uint63); (16%uint63, 42%uint63); (57%uint63, 15%uint63); (18%uint63, 48%uint63); (57%uint63, 17%uint63); (20%uint63, 49%uint63); (57%uint63, 19%uint63); (20%uint63, 49%uint63); (57%uint63, 19%uint63); (26%uint63, 21%uint63); (27%uint63, 21%uint63); (23%uint63, 25%uint63); (30%uint63, 21%uint63); (6%uint63, 22%uint63); (28%uint63, 44%uint63); (28%uint63, 46%uint63); (23%uint63, 29%uint63); (6%uint63, 22%uint63); (28%uint63, 53%uint63); (54%uint63, 42%uint63); (57%uint63, 15%uint63); (56%uint63, 42%uint63); (58%uint63, 21%uint63); (55%uint63, 45%uint63); (55%uint63, 47%uint63); (58%uint63, 21%uint63); (32%uint63, 40%uint63); (57%uint63, 31%uint63); (58%uint63, 21%uint63); (57%uint63, 33%uint63); (58%uint63, 21%uint63); (57%uint63, 38%uint63); (35%uint63, 24%uint63); (39%uint63, 37%uint63); (36%uint63, 24%uint63); (41%uint63, 37%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (23%uint63, 51%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (36%uint63, 24%uint63); (57%uint63, 17%uint63); (23%uint63, 52%uint63); (57%uint63, 17%uint63); (23%uint63, 59%uint63); (28%uint63, 53%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (43%uint63, 34%uint63); (6%uint63, 22%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 59%uint63); (8%uint63, 60%uint63); (2%uint63, 7%uint63); (14%uint63, 61%uint63); (2%uint63, 9%uint63); (15%uint63, 62%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (19%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (20%uint63, 63%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (36%uint63, 26%uint63); (38%uint63, 27%uint63); (46%uint63, 28%uint63); (49%uint63, 29%uint63); (49%uint63, 29%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 40%uint63); (39%uint63, 60%uint63); (43%uint63, 60%uint63); (2%uint63, 42%uint63); (45%uint63, 60%uint63); (2%uint63, 44%uint63); (2%uint63, 9%uint63); (48%uint63, 60%uint63); (20%uint63, 63%uint63); (50%uint63, 60%uint63); (2%uint63, 9%uint63); (51%uint63, 60%uint63); (2%uint63, 9%uint63); (2%uint63, 47%uint63); (51%uint63, 60%uint63); (2%uint63, 9%uint63); (2%uint63, 47%uint63); (2%uint63, 9%uint63); (2%uint63, 9%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (17%uint63, 63%uint63); (2%uint63, 58%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (14%uint63, 3%uint63); (61%uint63, 4%uint63); (61%uint63, 5%uint63); (61%uint63, 6%uint63); (61%uint63, 7%uint63); (61%uint63, 8%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (25%uint63, 16%uint63); (20%uint63, 15%uint63); (26%uint63, 49%uint63); (27%uint63, 51%uint63); (62%uint63, 21%uint63); (13%uint63, 12%uint63); (22%uint63, 44%uint63); (23%uint63, 45%uint63); (24%uint63, 46%uint63); (47%uint63, 51%uint63); (61%uint63, 35%uint63); (54%uint63, 51%uint63); (55%uint63, 51%uint63); (56%uint63, 51%uint63); (25%uint63, 38%uint63); (25%uint63, 39%uint63); (25%uint63, 40%uint63); (32%uint63, 46%uint63); (36%uint63, 46%uint63); (37%uint63, 46%uint63); (37%uint63, 46%uint63); (56%uint63, 51%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (61%uint63, 52%uint63); (56%uint63, 51%uint63); (56%uint63, 51%uint63); (13%uint63, 17%uint63); (13%uint63, 18%uint63); (13%uint63, 19%uint63); (61%uint63, 35%uint63); (61%uint63, 35%uint63); (61%uint63, 35%uint63); (62%uint63, 41%uint63); (62%uint63, 42%uint63); (62%uint63, 43%uint63); (25%uint63, 53%uint63); (20%uint63, 33%uint63); (13%uint63, 48%uint63); (20%uint63, 34%uint63); (13%uint63, 50%uint63); (61%uint63, 7%uint63); (13%uint63, 28%uint63); (25%uint63, 57%uint63); (25%uint63, 58%uint63); (25%uint63, 59%uint63); (13%uint63, 29%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (61%uint63, 35%uint63); (27%uint63, 51%uint63); (27%uint63, 51%uint63); (27%uint63, 51%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 32%uint63); (5%uint63, 34%uint63); (8%uint63, 32%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 44%uint63); (13%uint63, 45%uint63); (14%uint63, 46%uint63); (15%uint63, 32%uint63); (16%uint63, 32%uint63); (17%uint63, 32%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (21%uint63, 59%uint63); (22%uint63, 60%uint63); (24%uint63, 61%uint63); (23%uint63, 32%uint63); (26%uint63, 32%uint63); (6%uint63, 25%uint63); (27%uint63, 32%uint63); (29%uint63, 62%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 62%uint63); (27%uint63, 32%uint63); (39%uint63, 31%uint63); (56%uint63, 38%uint63); (33%uint63, 34%uint63); (41%uint63, 32%uint63); (39%uint63, 37%uint63); (49%uint63, 32%uint63); (35%uint63, 34%uint63); (56%uint63, 63%uint63); (56%uint63, 38%uint63); (7%uint63, 36%uint63); (42%uint63, 32%uint63); (6%uint63, 43%uint63); (6%uint63, 55%uint63); (40%uint63, 46%uint63); (39%uint63, 48%uint63); (39%uint63, 50%uint63); (39%uint63, 51%uint63); (58%uint63, 32%uint63); (56%uint63, 63%uint63); (6%uint63, 57%uint63); (56%uint63, 63%uint63); (56%uint63, 63%uint63); (27%uint63, 32%uint63); (54%uint63, 34%uint63); (49%uint63, 32%uint63); (52%uint63, 61%uint63); (7%uint63, 53%uint63); (47%uint63, 46%uint63); (6%uint63, 55%uint63); (39%uint63, 51%uint63); (39%uint63, 51%uint63); (39%uint63, 51%uint63); (39%uint63, 51%uint63); (56%uint63, 38%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 33%uint63); (5%uint63, 32%uint63); (8%uint63, 33%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 40%uint63); (14%uint63, 41%uint63); (15%uint63, 42%uint63); (13%uint63, 33%uint63); (6%uint63, 18%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (22%uint63, 54%uint63); (24%uint63, 55%uint63); (25%uint63, 56%uint63); (6%uint63, 27%uint63); (21%uint63, 33%uint63); (6%uint63, 28%uint63); (23%uint63, 33%uint63); (26%uint63, 33%uint63); (6%uint63, 28%uint63); (29%uint63, 60%uint63); (29%uint63, 60%uint63); (26%uint63, 33%uint63); (38%uint63, 31%uint63); (57%uint63, 44%uint63); (38%uint63, 36%uint63); (34%uint63, 32%uint63); (37%uint63, 33%uint63); (47%uint63, 32%uint63); (57%uint63, 44%uint63); (6%uint63, 39%uint63); (7%uint63, 35%uint63); (43%uint63, 42%uint63); (38%uint63, 50%uint63); (38%uint63, 51%uint63); (38%uint63, 53%uint63); (46%uint63, 33%uint63); (57%uint63, 44%uint63); (6%uint63, 48%uint63); (6%uint63, 58%uint63); (45%uint63, 33%uint63); (52%uint63, 42%uint63); (47%uint63, 32%uint63); (57%uint63, 44%uint63); (57%uint63, 44%uint63); (61%uint63, 33%uint63); (57%uint63, 44%uint63); (38%uint63, 53%uint63); (38%uint63, 53%uint63); (38%uint63, 53%uint63); (7%uint63, 49%uint63); (59%uint63, 56%uint63); (26%uint63, 33%uint63); (38%uint63, 53%uint63); (6%uint63, 63%uint63); (6%uint63, 48%uint63); (59%uint63, 56%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 4%uint63); (35%uint63, 8%uint63); (15%uint63, 14%uint63); (38%uint63, 11%uint63); (42%uint63, 12%uint63); (27%uint63, 13%uint63); (5%uint63, 7%uint63); (34%uint63, 16%uint63); (37%uint63, 17%uint63); (5%uint63, 9%uint63); (5%uint63, 10%uint63); (18%uint63, 46%uint63); (63%uint63, 20%uint63); (60%uint63, 21%uint63); (22%uint63, 49%uint63); (23%uint63, 52%uint63); (60%uint63, 26%uint63); (53%uint63, 25%uint63); (63%uint63, 31%uint63); (5%uint63, 19%uint63); (60%uint63, 32%uint63); (60%uint63, 36%uint63); (61%uint63, 30%uint63); (44%uint63, 52%uint63); (5%uint63, 24%uint63); (42%uint63, 43%uint63); (61%uint63, 39%uint63); (61%uint63, 45%uint63); (51%uint63, 52%uint63); (63%uint63, 58%uint63); (5%uint63, 28%uint63); (37%uint63, 47%uint63); (42%uint63, 48%uint63); (35%uint63, 8%uint63); (5%uint63, 29%uint63); (42%uint63, 50%uint63); (35%uint63, 8%uint63); (56%uint63, 52%uint63); (37%uint63, 54%uint63); (37%uint63, 55%uint63); (35%uint63, 8%uint63); (5%uint63, 33%uint63); (60%uint63, 36%uint63); (56%uint63, 52%uint63); (63%uint63, 20%uint63); (23%uint63, 52%uint63); (5%uint63, 40%uint63); (63%uint63, 20%uint63); (5%uint63, 41%uint63); (60%uint63, 36%uint63); (63%uint63, 20%uint63); (42%uint63, 62%uint63); (23%uint63, 52%uint63); (23%uint63, 52%uint63); (60%uint63, 36%uint63); (37%uint63, 55%uint63); (63%uint63, 58%uint63); (61%uint63, 45%uint63); (35%uint63, 8%uint63); (42%uint63, 62%uint63); (5%uint63, 57%uint63); (60%uint63, 21%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (11%uint63, 22%uint63); (15%uint63, 53%uint63); (12%uint63, 25%uint63); (17%uint63, 50%uint63); (19%uint63, 31%uint63); (13%uint63, 35%uint63); (15%uint63, 62%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (20%uint63, 10%uint63); (17%uint63, 60%uint63); (17%uint63, 61%uint63); (17%uint63, 61%uint63); (14%uint63, 21%uint63); (13%uint63, 54%uint63); (12%uint63, 36%uint63); (13%uint63, 55%uint63); (12%uint63, 38%uint63); (13%uint63, 56%uint63); (12%uint63, 40%uint63); (13%uint63, 57%uint63); (12%uint63, 42%uint63); (13%uint63, 58%uint63); (12%uint63, 44%uint63); (13%uint63, 59%uint63); (12%uint63, 46%uint63); (13%uint63, 59%uint63); (12%uint63, 48%uint63); (18%uint63, 24%uint63); (19%uint63, 31%uint63); (12%uint63, 48%uint63); (16%uint63, 23%uint63); (14%uint63, 26%uint63); (14%uint63, 27%uint63); (14%uint63, 28%uint63); (14%uint63, 29%uint63); (14%uint63, 30%uint63); (14%uint63, 30%uint63); (18%uint63, 51%uint63); (18%uint63, 51%uint63); (16%uint63, 32%uint63); (16%uint63, 33%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_00 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0RA_1LE0LF_0LA0LD_0LE0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0LA_1RE0RF_0RA0RD_0RE0LA_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0RA_1LE0LF_0LA0LD_0LE1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0LA_1RE0RF_0RA0RD_0RE1RB_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LE_1LC---_1LF0LB_1RA0LE_0RF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RE_1RC---_1RF0RB_1LA0RE_0LF1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_03 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD1RF_1LE0RA_1LC0LE_---0LB_0LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD1LF_1RE0LA_1RC0RE_---0RB_0RG1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_04 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD1RF_1LE0RA_1LC0LE_---0LB_0RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD1LF_1RE0LA_1RC0RE_---0RB_0LC1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_05 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD1RF_1LE0RA_1LC0LE_---0LB_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD1LF_1RE0LA_1RC0RE_---0RB_0LC1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_06 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RD_1RC1RB_1LF0LE_1RA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RE_1RD0LD_1LC1LB_1RF0RE_1LA0RC_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD1RB_1LB0LD_1LD0RF_---1RA_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD1LB_1RB0RD_1RD0LF_---1LA_1LE0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_08 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD1RB_1LB0LD_1LD0RF_---1RA_1RE1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD1LB_1RB0RD_1RD0LF_---1LA_1LE1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_09 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RE_0LE0RG_1RB0LB_0LD0LF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD1LE_0RE0LG_1LB0RB_0RD0RF_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_10 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RE_0LE0LA_1RA0LF_0LE0LC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LE_0RE0RA_1LA0RF_0RE0RC_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_11 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE0LF_1LC1RE_1RG0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE0RF_1RC1LE_1LG0LF_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_12 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE0LF_1RG1RF_1LC0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE0RF_1LG1LF_1RC0LE_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_13 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE0LG_1RG1RF_1LC---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE0RG_1LG1LF_1RC---_0LA0LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_14 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE1LF_1LC1RE_0LB0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE1RF_1RC1LE_0RB0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_15 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE1LF_1LC1RE_1RB0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE1RF_1RC1LE_1LB0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_16 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LD_0LE1LF_1LC1RE_1RF0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RD_0RE1RF_1RC1LE_1LF0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_17 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LC1RD_0LD0LF_1RG0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RC1LD_0RD0RF_1LG0LF_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_18 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LC1RD_0LD1LF_1RF0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RC1LD_0RD1RF_1LF0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_19 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LE1LB_1LC1LF_0RC0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RE1RB_1RC1RF_0LC0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_20 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LE1LB_1LC1LF_0RD0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RE1RB_1RC1RF_0LD0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_21 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LE1RG_1LC1LF_0RC0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RE1LG_1RC1RF_0LC0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_22 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LE_1LE1RG_1LC1LF_0RC0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RE_1RE1LG_1RC1RF_0LC0LD_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_23 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LF_0RE0RA_1RF0LG_1LC1LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RF_0LE0LA_1LF0RG_1RC1RD_0LA---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_24 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0LF_0RE0RA_1RF1LB_1LC1LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0RF_0LE0LA_1LF1RB_1RC1RD_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_25 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RF_1LE1LF_1RF0LD_0LE0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LF_1RE1RF_1LF0RD_0RE0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_26 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1LF_1LE1LF_1RB0LD_0RE0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1RF_1RE1RF_1LB0RD_0LE0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_27 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RF_1LE1LF_1RB0LD_0RE0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LF_1RE1RF_1LB0RD_0LE0LA_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_28 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RF_1LE1LF_1RB0LD_0RE0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LF_1RE1RF_1LB0RD_0LE0LA_1RC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_29 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RF_1LE1LF_1RF0LD_0LE0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LF_1RE1RF_1LF0RD_0RE0LA_1RC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_30 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_31 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_0LG0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_0RG0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_32 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_1LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_1RA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_33 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_1LA---_0LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_1RA---_0RE0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_34 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD0LF_1LE0RB_1RA1LF_0LF1LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD0RF_1RE0LB_1LA1RF_0RF1RD_---0LE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_35 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD0LG_0RE1LG_1RF---_1LD0RA_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD0RG_0LE1RG_1LF---_1RD0LA_1RC1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_36 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD0RE_1LE0RB_0RA1LF_0LF1LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD0LE_1RE0LB_0LA1RF_0RF1RD_---1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_37 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1LF_1LE1LF_1RB0LD_0RE0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1RF_1RE1RF_1LB0RD_0LE0LA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_38 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1RF_1LE1LF_1RB0LD_0RE0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1LF_1RE1RF_1LB0RD_0LE0LA_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_39 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1RF_1LE1LF_1RB0LD_0RE0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1LF_1RE1RF_1LB0RD_0LE0LA_1RC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_40 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LD_0LE1LF_1LC1RE_1RB0RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0RD_0RE1RF_1RC1LE_1LB0LA_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_41 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LD_0LE1LF_1LC1RE_1RB0RA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0RD_0RE1RF_1RC1LE_1LB0LA_1RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_42 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD1LB_0RE0RA_---0RF_1RA0RD_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD1RB_0LE0LA_---0LF_1LA0LD_1LA1RD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_43 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RD1LG_1LB0RE_---1RF_1LC0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RB1RC_1LD1RG_1RB0LE_---1LF_1RC0LF_1LA0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_44 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RF0LD_0LC0LE_1LD0RA_0RB1RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RB1LC_1LF0RD_0RC0RE_1RD0LA_0LB1LA_1RC---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_45 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1LE0RE_1LF0RF_1RA0LG_1LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1RE0LE_1RF0LF_1LA0RG_1RD0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_46 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE0LG_0RF0LF_1LC1LC_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE0RG_0LF0RF_1RC1RC_0LA0LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_47 : ~halts (TM_from_str "1RB1RG_1LC---_1RA1LD_1LE1LC_1RF0RA_0LC0LF_1RE1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC---_1LA1RD_1RE1RC_1LF0LA_0RC0RF_1LE1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_48 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LE1LD_1RE0RA_1LG0RF_---0RD_0RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RA_1RE1RD_1LE0LA_1RG0LF_---0LD_0LB0RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_49 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD0LB_1RB0LE_0RC1LF_0RA0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RA_1LD0RB_1LB0RE_0LC1RF_0LA0RC_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_50 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LB_1RE0RG_0RA1RF_---0RE_1RC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RB_1LE0LG_0LA1LF_---0LE_1LC1LD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_51 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LF0RD_---1RE_1RC0RG_1RE1LB_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RF0LD_---1LE_1LC0LG_1LE1RB_0LA0RG") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_52 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LE0RD_1RF1LB_1LD0LD_1RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RC_0RE0LD_1LF1RB_1RD0RD_1LA1LF_---0RE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_53 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LB1RC_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RD_1RB1LC_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_54 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_1LE0LC_0LB0RF_0RA0RB_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_1RE0RC_0RB0LF_0LA0LB_1RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_55 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LB_1RD0RA_1RG0LF_0RB1RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RB_1LD0LA_1LG0RF_0LB1LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_56 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD0LB_---1RA_1LF0RB_1RD1LB_1RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD0RB_---1LA_1RF0LB_1LD1RB_1LC0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_57 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RG0LD_0LE0LC_1RE0RF_1RA---_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_0LG0RD_0RE0RC_1LE0LF_1LA---_0RB0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_58 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LB_1RE0LC_1RB0RF_0RD0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RB_1LE0RC_1LB0LF_0LD0LA_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_59 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LB_1RE0LC_1RB0RF_0RD1RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RB_1LE0RC_1LB0LF_0LD1LA_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_60 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1RC_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD1LC_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_61 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA1LD_0LC1LA_0LC1RF_0RE1RA_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA1RD_0RC1RA_0RC1LF_0LE1LA_---1RB") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_62 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LD0LB_0LE0RE_1RF0RA_1RD1LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RF_0RD0RB_0RE0LE_1LF0LA_1LD1RD_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_63 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LD1LB_0RE0LC_0RF0LE_1RA0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0RF_1RD1RB_0LE0RC_0LF0RE_1LA0LA_---0LD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_64 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RD0LE_0LD1RF_1RB0LF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RD0RB_1LD0RE_0RD1LF_1LB0RF_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_65 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0RD_1RE0LE_1LF0RA_1LD0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0LD_1LE0RE_1RF0LA_1RD0RF_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_66 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RB0RC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LB0LC_1LA0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_67 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RB1RC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LB1LC_1LA0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_68 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RC0RE_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LC0LE_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_69 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RC0RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LC0LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_70 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RC1RE_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LC1LE_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_71 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_0LB1LG_---1RF_0RC1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_0RB1RG_---1LF_0LC1LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_72 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1LE1LB_1RF1LA_---0RB_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1RE1RB_1LF1RA_---0LB_1LD0LE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_73 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LA_0RF1RE_---1RB_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RA_0LF1LE_---1LB_0RD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_74 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LA_1RF1RE_---0LB_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RA_1LF1LE_---0RB_0RD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_75 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0RE0LB_1RB0LF_1LE1RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0LE0RB_1LB0RF_1RE1LD_1LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_76 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RE0LB_---0RF_1RA0RD_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1LE0RB_---0LF_1LA0LD_0RE1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_77 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LE1LB_1RF0LB_---1RB_0LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_1RE1RB_1LF0RB_---1LB_0RG0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_78 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LB0LC_0RF1LD_0LB1RF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_1RB0RC_0LF1RD_0RB1LF_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_79 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1LF_0RC1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1RF_0LC1LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_80 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RB0RC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LB0LC_1LA0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_81 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RB1RC_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LB1LC_1LA0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_82 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RC0RE_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LC0LE_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_83 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RC0RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LC0LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_84 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RC1RE_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LC1LE_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_85 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LB1LG_---1RF_0RC1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RB1RG_---1LF_0LC1LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_86 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE1LD_0LC0LB_1RF1LB_---1RE_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE1RD_0RC0RB_1LF1RB_---1LE_1LD0LE") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_075_87 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RG1LD_1LE0LB_1RF0LC_---1RD_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LG1RD_1RE0RB_1LF0RC_---1LD_0LA1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_88 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LF0RD_---1RE_1RC0LF_1RG1LB_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LB_1RF0LD_---1LE_1LC0RF_1LG1RB_0LB0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_075_89 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LF0LD_1LE0LB_1RC0RB_0RG1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RF0RD_1RE0RB_1LC0LB_0LG1RD_1LA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_90 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_1LC1LE_1RA0LF_1RE0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LE0RD_1RC1RE_1LA0RF_1LE0RC_1LF---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_91 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RB1RD_0RB1LE_1LF0LE_1RA0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LB1LD_0LB1RE_1RF0RE_1LA0RB_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_92 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LB0LF_0RB1RA_0LC1LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RB0RF_0LB1LA_0RC1RD_0RE---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_93 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LB0LF_0RB1RA_0LC1LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RB0RF_0LB1LA_0RC1RD_1LB---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_075_94 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LB1LF_1RA0RF_0LC0RC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RB1RF_1LA0LF_0RC0LC_1LA---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_075_95 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE1LC_1RE0RB_1RA1RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE1RC_1LE0LB_1LA1LC_0LB---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_96 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_0RA0RE_0RF---_1RB1LA_0LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RB_0LA0LE_0LF---_1LB1RA_0RF0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_97 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0LD1LB_0RA0RE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0RD1RB_0LA0LE_---0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_98 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0LD1LB_0RA1RE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0RD1RB_0LA1LE_---0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_075_99 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE1RF_0LD1LB_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_1LE1LF_0RD1RB_0LA1LF_---0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
