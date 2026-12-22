(* FAR7_067.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 67/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (22%uint63, 3%uint63); (23%uint63, 4%uint63); (28%uint63, 6%uint63); (14%uint63, 8%uint63); (46%uint63, 7%uint63); (47%uint63, 9%uint63); (24%uint63, 16%uint63); (49%uint63, 13%uint63); (15%uint63, 45%uint63); (25%uint63, 30%uint63); (26%uint63, 31%uint63); (49%uint63, 17%uint63); (14%uint63, 11%uint63); (14%uint63, 12%uint63); (22%uint63, 18%uint63); (49%uint63, 29%uint63); (23%uint63, 27%uint63); (61%uint63, 59%uint63); (62%uint63, 60%uint63); (62%uint63, 63%uint63); (32%uint63, 45%uint63); (33%uint63, 45%uint63); (39%uint63, 45%uint63); (40%uint63, 45%uint63); (41%uint63, 45%uint63); (28%uint63, 38%uint63); (34%uint63, 45%uint63); (49%uint63, 29%uint63); (22%uint63, 57%uint63); (22%uint63, 58%uint63); (14%uint63, 19%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (26%uint63, 31%uint63); (26%uint63, 31%uint63); (26%uint63, 31%uint63); (46%uint63, 52%uint63); (14%uint63, 35%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (23%uint63, 50%uint63); (62%uint63, 63%uint63); (62%uint63, 63%uint63); (24%uint63, 51%uint63); (54%uint63, 45%uint63); (55%uint63, 45%uint63); (62%uint63, 63%uint63); (56%uint63, 45%uint63); (28%uint63, 53%uint63); (22%uint63, 42%uint63); (47%uint63, 9%uint63); (46%uint63, 52%uint63); (14%uint63, 43%uint63); (14%uint63, 44%uint63); (14%uint63, 48%uint63); (23%uint63, 27%uint63); (23%uint63, 27%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (41%uint63, 45%uint63); (41%uint63, 45%uint63); (22%uint63, 58%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (22%uint63, 4%uint63); (23%uint63, 5%uint63); (6%uint63, 24%uint63); (7%uint63, 25%uint63); (26%uint63, 8%uint63); (27%uint63, 9%uint63); (10%uint63, 28%uint63); (11%uint63, 29%uint63); (30%uint63, 12%uint63); (32%uint63, 13%uint63); (14%uint63, 31%uint63); (15%uint63, 33%uint63); (36%uint63, 16%uint63); (37%uint63, 17%uint63); (18%uint63, 34%uint63); (19%uint63, 35%uint63); (38%uint63, 20%uint63); (38%uint63, 20%uint63); (19%uint63, 35%uint63); (3%uint63, 39%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (3%uint63, 41%uint63); (3%uint63, 43%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (3%uint63, 45%uint63); (3%uint63, 47%uint63); (22%uint63, 4%uint63); (3%uint63, 56%uint63); (22%uint63, 4%uint63); (3%uint63, 58%uint63); (3%uint63, 60%uint63); (3%uint63, 60%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (22%uint63, 4%uint63); (3%uint63, 39%uint63); (10%uint63, 28%uint63); (3%uint63, 39%uint63); (10%uint63, 28%uint63); (3%uint63, 39%uint63); (10%uint63, 28%uint63); (3%uint63, 39%uint63); (10%uint63, 28%uint63); (3%uint63, 39%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (3%uint63, 41%uint63); (14%uint63, 31%uint63); (3%uint63, 39%uint63); (14%uint63, 31%uint63); (3%uint63, 39%uint63); (14%uint63, 31%uint63); (3%uint63, 39%uint63); (14%uint63, 31%uint63); (10%uint63, 28%uint63); (3%uint63, 47%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 11%uint63); (8%uint63, 12%uint63); (6%uint63, 16%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (10%uint63, 12%uint63); (32%uint63, 17%uint63); (13%uint63, 12%uint63); (33%uint63, 18%uint63); (37%uint63, 11%uint63); (38%uint63, 11%uint63); (34%uint63, 19%uint63); (35%uint63, 20%uint63); (36%uint63, 21%uint63); (8%uint63, 24%uint63); (8%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 30%uint63); (8%uint63, 31%uint63); (14%uint63, 12%uint63); (15%uint63, 12%uint63); (47%uint63, 11%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (54%uint63, 11%uint63); (57%uint63, 11%uint63); (60%uint63, 11%uint63); (62%uint63, 11%uint63); (63%uint63, 11%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (25%uint63, 16%uint63); (26%uint63, 16%uint63); (36%uint63, 40%uint63); (8%uint63, 43%uint63); (36%uint63, 42%uint63); (8%uint63, 43%uint63); (63%uint63, 11%uint63); (36%uint63, 42%uint63); (48%uint63, 21%uint63); (5%uint63, 49%uint63); (46%uint63, 16%uint63); (5%uint63, 9%uint63); (39%uint63, 12%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (5%uint63, 55%uint63); (5%uint63, 9%uint63); (52%uint63, 16%uint63); (41%uint63, 12%uint63); (5%uint63, 58%uint63); (56%uint63, 16%uint63); (44%uint63, 12%uint63); (5%uint63, 58%uint63); (59%uint63, 16%uint63); (5%uint63, 58%uint63); (61%uint63, 16%uint63); (61%uint63, 16%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 24%uint63); (7%uint63, 25%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 36%uint63); (11%uint63, 37%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 53%uint63); (15%uint63, 54%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 54%uint63); (19%uint63, 54%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 54%uint63); (23%uint63, 22%uint63); (26%uint63, 31%uint63); (2%uint63, 29%uint63); (57%uint63, 27%uint63); (58%uint63, 28%uint63); (2%uint63, 30%uint63); (39%uint63, 31%uint63); (41%uint63, 31%uint63); (34%uint63, 38%uint63); (35%uint63, 40%uint63); (47%uint63, 45%uint63); (44%uint63, 37%uint63); (46%uint63, 37%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (58%uint63, 42%uint63); (58%uint63, 43%uint63); (58%uint63, 50%uint63); (2%uint63, 48%uint63); (58%uint63, 52%uint63); (2%uint63, 49%uint63); (41%uint63, 31%uint63); (41%uint63, 31%uint63); (2%uint63, 55%uint63); (47%uint63, 45%uint63); (2%uint63, 56%uint63); (2%uint63, 51%uint63); (35%uint63, 61%uint63); (35%uint63, 62%uint63); (41%uint63, 31%uint63); (63%uint63, 40%uint63); (41%uint63, 31%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (15%uint63, 54%uint63); (15%uint63, 54%uint63); (2%uint63, 29%uint63); (2%uint63, 29%uint63); (46%uint63, 37%uint63); (46%uint63, 37%uint63); (58%uint63, 52%uint63); (58%uint63, 52%uint63); (2%uint63, 33%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 45%uint63); (51%uint63, 21%uint63); (16%uint63, 46%uint63); (17%uint63, 47%uint63); (18%uint63, 48%uint63); (19%uint63, 49%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (54%uint63, 24%uint63); (54%uint63, 25%uint63); (54%uint63, 26%uint63); (54%uint63, 34%uint63); (54%uint63, 40%uint63); (54%uint63, 42%uint63); (54%uint63, 43%uint63); (54%uint63, 44%uint63); (54%uint63, 44%uint63); (56%uint63, 23%uint63); (55%uint63, 6%uint63); (13%uint63, 22%uint63); (56%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 30%uint63); (63%uint63, 7%uint63); (13%uint63, 27%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (63%uint63, 8%uint63); (63%uint63, 9%uint63); (63%uint63, 10%uint63); (56%uint63, 35%uint63); (13%uint63, 33%uint63); (13%uint63, 37%uint63); (63%uint63, 11%uint63); (13%uint63, 41%uint63); (13%uint63, 41%uint63); (56%uint63, 36%uint63); (63%uint63, 11%uint63); (56%uint63, 38%uint63); (56%uint63, 39%uint63); (56%uint63, 39%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (52%uint63, 53%uint63); (62%uint63, 61%uint63); (56%uint63, 59%uint63); (60%uint63, 53%uint63); (54%uint63, 58%uint63); (54%uint63, 24%uint63); (55%uint63, 6%uint63); (56%uint63, 30%uint63); (13%uint63, 57%uint63); (62%uint63, 61%uint63); (56%uint63, 59%uint63); (62%uint63, 61%uint63); (54%uint63, 58%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 40%uint63); (8%uint63, 10%uint63); (5%uint63, 40%uint63); (9%uint63, 13%uint63); (31%uint63, 18%uint63); (7%uint63, 12%uint63); (7%uint63, 14%uint63); (7%uint63, 16%uint63); (6%uint63, 40%uint63); (41%uint63, 20%uint63); (19%uint63, 40%uint63); (11%uint63, 40%uint63); (23%uint63, 40%uint63); (54%uint63, 25%uint63); (24%uint63, 40%uint63); (56%uint63, 29%uint63); (15%uint63, 40%uint63); (22%uint63, 13%uint63); (17%uint63, 40%uint63); (56%uint63, 35%uint63); (7%uint63, 30%uint63); (27%uint63, 13%uint63); (28%uint63, 13%uint63); (21%uint63, 40%uint63); (56%uint63, 38%uint63); (7%uint63, 33%uint63); (7%uint63, 34%uint63); (26%uint63, 40%uint63); (48%uint63, 40%uint63); (7%uint63, 36%uint63); (56%uint63, 38%uint63); (49%uint63, 40%uint63); (50%uint63, 40%uint63); (32%uint63, 40%uint63); (37%uint63, 40%uint63); (39%uint63, 13%uint63); (32%uint63, 40%uint63); (7%uint63, 43%uint63); (3%uint63, 40%uint63); (7%uint63, 44%uint63); (47%uint63, 13%uint63); (50%uint63, 40%uint63); (42%uint63, 40%uint63); (53%uint63, 13%uint63); (53%uint63, 13%uint63); (7%uint63, 52%uint63); (58%uint63, 13%uint63); (59%uint63, 13%uint63); (60%uint63, 13%uint63); (61%uint63, 18%uint63); (50%uint63, 40%uint63); (7%uint63, 52%uint63); (7%uint63, 55%uint63); (45%uint63, 40%uint63); (7%uint63, 57%uint63); (46%uint63, 40%uint63); (7%uint63, 62%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (7%uint63, 36%uint63); (50%uint63, 40%uint63); (50%uint63, 40%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 46%uint63); (5%uint63, 46%uint63); (7%uint63, 11%uint63); (8%uint63, 15%uint63); (6%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (19%uint63, 46%uint63); (21%uint63, 17%uint63); (10%uint63, 46%uint63); (24%uint63, 46%uint63); (25%uint63, 46%uint63); (32%uint63, 20%uint63); (14%uint63, 46%uint63); (42%uint63, 26%uint63); (16%uint63, 46%uint63); (44%uint63, 30%uint63); (22%uint63, 15%uint63); (18%uint63, 46%uint63); (6%uint63, 23%uint63); (6%uint63, 33%uint63); (43%uint63, 46%uint63); (28%uint63, 15%uint63); (29%uint63, 15%uint63); (27%uint63, 46%uint63); (48%uint63, 38%uint63); (6%uint63, 35%uint63); (6%uint63, 36%uint63); (31%uint63, 46%uint63); (61%uint63, 40%uint63); (6%uint63, 34%uint63); (50%uint63, 46%uint63); (47%uint63, 46%uint63); (51%uint63, 46%uint63); (52%uint63, 46%uint63); (61%uint63, 40%uint63); (37%uint63, 46%uint63); (54%uint63, 46%uint63); (37%uint63, 46%uint63); (55%uint63, 46%uint63); (6%uint63, 39%uint63); (45%uint63, 15%uint63); (6%uint63, 41%uint63); (6%uint63, 57%uint63); (62%uint63, 46%uint63); (53%uint63, 15%uint63); (6%uint63, 49%uint63); (55%uint63, 46%uint63); (63%uint63, 15%uint63); (63%uint63, 15%uint63); (63%uint63, 15%uint63); (6%uint63, 57%uint63); (59%uint63, 15%uint63); (59%uint63, 15%uint63); (60%uint63, 17%uint63); (52%uint63, 46%uint63); (56%uint63, 46%uint63); (6%uint63, 57%uint63); (6%uint63, 23%uint63); (6%uint63, 49%uint63); (7%uint63, 58%uint63); (6%uint63, 36%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 56%uint63); (5%uint63, 56%uint63); (7%uint63, 10%uint63); (8%uint63, 14%uint63); (6%uint63, 11%uint63); (6%uint63, 13%uint63); (6%uint63, 15%uint63); (28%uint63, 17%uint63); (9%uint63, 56%uint63); (20%uint63, 56%uint63); (39%uint63, 19%uint63); (23%uint63, 56%uint63); (12%uint63, 56%uint63); (24%uint63, 56%uint63); (43%uint63, 22%uint63); (16%uint63, 56%uint63); (44%uint63, 29%uint63); (18%uint63, 56%uint63); (21%uint63, 14%uint63); (6%uint63, 32%uint63); (25%uint63, 56%uint63); (26%uint63, 14%uint63); (27%uint63, 14%uint63); (58%uint63, 34%uint63); (6%uint63, 33%uint63); (6%uint63, 35%uint63); (6%uint63, 31%uint63); (30%uint63, 56%uint63); (58%uint63, 38%uint63); (40%uint63, 56%uint63); (50%uint63, 56%uint63); (51%uint63, 56%uint63); (36%uint63, 56%uint63); (52%uint63, 56%uint63); (58%uint63, 38%uint63); (6%uint63, 48%uint63); (36%uint63, 56%uint63); (6%uint63, 41%uint63); (37%uint63, 14%uint63); (47%uint63, 56%uint63); (6%uint63, 57%uint63); (6%uint63, 45%uint63); (6%uint63, 46%uint63); (53%uint63, 56%uint63); (54%uint63, 56%uint63); (42%uint63, 14%uint63); (52%uint63, 56%uint63); (6%uint63, 57%uint63); (61%uint63, 14%uint63); (62%uint63, 14%uint63); (63%uint63, 14%uint63); (49%uint63, 14%uint63); (49%uint63, 14%uint63); (28%uint63, 17%uint63); (60%uint63, 56%uint63); (52%uint63, 56%uint63); (6%uint63, 59%uint63); (54%uint63, 56%uint63); (7%uint63, 10%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 62%uint63); (5%uint63, 62%uint63); (7%uint63, 10%uint63); (8%uint63, 15%uint63); (6%uint63, 11%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (19%uint63, 17%uint63); (9%uint63, 62%uint63); (18%uint63, 62%uint63); (22%uint63, 62%uint63); (24%uint63, 62%uint63); (32%uint63, 21%uint63); (14%uint63, 62%uint63); (40%uint63, 26%uint63); (16%uint63, 62%uint63); (23%uint63, 15%uint63); (6%uint63, 25%uint63); (41%uint63, 31%uint63); (20%uint63, 62%uint63); (28%uint63, 15%uint63); (6%uint63, 33%uint63); (29%uint63, 15%uint63); (39%uint63, 62%uint63); (27%uint63, 62%uint63); (48%uint63, 38%uint63); (6%uint63, 35%uint63); (6%uint63, 37%uint63); (61%uint63, 45%uint63); (30%uint63, 62%uint63); (6%uint63, 34%uint63); (50%uint63, 62%uint63); (46%uint63, 62%uint63); (51%uint63, 62%uint63); (61%uint63, 45%uint63); (52%uint63, 62%uint63); (36%uint63, 62%uint63); (42%uint63, 15%uint63); (6%uint63, 43%uint63); (6%uint63, 44%uint63); (6%uint63, 56%uint63); (49%uint63, 62%uint63); (53%uint63, 62%uint63); (36%uint63, 62%uint63); (47%uint63, 15%uint63); (6%uint63, 63%uint63); (6%uint63, 54%uint63); (58%uint63, 15%uint63); (29%uint63, 15%uint63); (29%uint63, 15%uint63); (29%uint63, 15%uint63); (58%uint63, 15%uint63); (53%uint63, 62%uint63); (57%uint63, 62%uint63); (52%uint63, 62%uint63); (60%uint63, 17%uint63); (6%uint63, 63%uint63); (7%uint63, 55%uint63); (6%uint63, 25%uint63); (6%uint63, 54%uint63); (59%uint63, 62%uint63); (52%uint63, 62%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 42%uint63); (5%uint63, 42%uint63); (8%uint63, 10%uint63); (9%uint63, 13%uint63); (6%uint63, 11%uint63); (28%uint63, 17%uint63); (6%uint63, 14%uint63); (6%uint63, 15%uint63); (7%uint63, 42%uint63); (19%uint63, 42%uint63); (40%uint63, 20%uint63); (12%uint63, 42%uint63); (21%uint63, 42%uint63); (22%uint63, 42%uint63); (45%uint63, 25%uint63); (16%uint63, 42%uint63); (47%uint63, 30%uint63); (23%uint63, 13%uint63); (18%uint63, 42%uint63); (26%uint63, 13%uint63); (27%uint63, 13%uint63); (6%uint63, 32%uint63); (58%uint63, 36%uint63); (24%uint63, 42%uint63); (6%uint63, 34%uint63); (6%uint63, 35%uint63); (6%uint63, 31%uint63); (58%uint63, 39%uint63); (29%uint63, 42%uint63); (37%uint63, 42%uint63); (49%uint63, 42%uint63); (58%uint63, 39%uint63); (50%uint63, 42%uint63); (51%uint63, 42%uint63); (33%uint63, 42%uint63); (38%uint63, 13%uint63); (6%uint63, 54%uint63); (33%uint63, 42%uint63); (6%uint63, 41%uint63); (43%uint63, 42%uint63); (62%uint63, 42%uint63); (44%uint63, 13%uint63); (6%uint63, 57%uint63); (6%uint63, 52%uint63); (55%uint63, 13%uint63); (6%uint63, 53%uint63); (55%uint63, 13%uint63); (59%uint63, 13%uint63); (60%uint63, 13%uint63); (61%uint63, 13%uint63); (46%uint63, 42%uint63); (48%uint63, 42%uint63); (51%uint63, 42%uint63); (6%uint63, 57%uint63); (28%uint63, 17%uint63); (51%uint63, 42%uint63); (6%uint63, 53%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (8%uint63, 63%uint63); (56%uint63, 42%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 46%uint63); (5%uint63, 46%uint63); (7%uint63, 11%uint63); (8%uint63, 14%uint63); (6%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (18%uint63, 46%uint63); (20%uint63, 16%uint63); (10%uint63, 46%uint63); (24%uint63, 46%uint63); (25%uint63, 46%uint63); (15%uint63, 46%uint63); (32%uint63, 19%uint63); (17%uint63, 46%uint63); (43%uint63, 26%uint63); (22%uint63, 14%uint63); (21%uint63, 46%uint63); (6%uint63, 23%uint63); (45%uint63, 30%uint63); (6%uint63, 34%uint63); (37%uint63, 46%uint63); (27%uint63, 14%uint63); (28%uint63, 14%uint63); (29%uint63, 46%uint63); (6%uint63, 36%uint63); (6%uint63, 38%uint63); (49%uint63, 35%uint63); (33%uint63, 46%uint63); (47%uint63, 46%uint63); (6%uint63, 31%uint63); (62%uint63, 40%uint63); (53%uint63, 46%uint63); (42%uint63, 46%uint63); (54%uint63, 46%uint63); (44%uint63, 14%uint63); (55%uint63, 46%uint63); (51%uint63, 46%uint63); (42%uint63, 46%uint63); (52%uint63, 46%uint63); (62%uint63, 40%uint63); (6%uint63, 39%uint63); (6%uint63, 58%uint63); (6%uint63, 41%uint63); (59%uint63, 46%uint63); (50%uint63, 14%uint63); (52%uint63, 46%uint63); (6%uint63, 48%uint63); (6%uint63, 58%uint63); (57%uint63, 14%uint63); (57%uint63, 14%uint63); (63%uint63, 14%uint63); (63%uint63, 14%uint63); (63%uint63, 14%uint63); (60%uint63, 16%uint63); (6%uint63, 58%uint63); (55%uint63, 46%uint63); (7%uint63, 61%uint63); (6%uint63, 23%uint63); (56%uint63, 46%uint63); (6%uint63, 48%uint63); (6%uint63, 38%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 4%uint63); (3%uint63, 9%uint63); (6%uint63, 28%uint63); (10%uint63, 12%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (21%uint63, 13%uint63); (22%uint63, 14%uint63); (15%uint63, 40%uint63); (11%uint63, 31%uint63); (5%uint63, 16%uint63); (24%uint63, 40%uint63); (25%uint63, 40%uint63); (26%uint63, 40%uint63); (17%uint63, 28%uint63); (42%uint63, 23%uint63); (5%uint63, 18%uint63); (22%uint63, 47%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (19%uint63, 31%uint63); (20%uint63, 31%uint63); (49%uint63, 40%uint63); (41%uint63, 28%uint63); (44%uint63, 28%uint63); (45%uint63, 28%uint63); (5%uint63, 59%uint63); (29%uint63, 12%uint63); (43%uint63, 55%uint63); (42%uint63, 32%uint63); (37%uint63, 12%uint63); (49%uint63, 40%uint63); (42%uint63, 35%uint63); (42%uint63, 36%uint63); (49%uint63, 40%uint63); (49%uint63, 40%uint63); (46%uint63, 57%uint63); (49%uint63, 40%uint63); (42%uint63, 38%uint63); (50%uint63, 40%uint63); (5%uint63, 60%uint63); (27%uint63, 31%uint63); (5%uint63, 30%uint63); (5%uint63, 61%uint63); (5%uint63, 62%uint63); (5%uint63, 33%uint63); (26%uint63, 40%uint63); (22%uint63, 47%uint63); (45%uint63, 28%uint63); (51%uint63, 28%uint63); (5%uint63, 48%uint63); (54%uint63, 57%uint63); (56%uint63, 57%uint63); (5%uint63, 34%uint63); (52%uint63, 12%uint63); (5%uint63, 39%uint63); (53%uint63, 12%uint63); (42%uint63, 23%uint63); (42%uint63, 23%uint63); (22%uint63, 47%uint63); (22%uint63, 47%uint63); (22%uint63, 47%uint63); (42%uint63, 38%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 31%uint63); (5%uint63, 46%uint63); (8%uint63, 10%uint63); (9%uint63, 13%uint63); (6%uint63, 11%uint63); (29%uint63, 16%uint63); (6%uint63, 14%uint63); (6%uint63, 15%uint63); (7%uint63, 46%uint63); (20%uint63, 46%uint63); (41%uint63, 18%uint63); (12%uint63, 46%uint63); (23%uint63, 46%uint63); (24%uint63, 46%uint63); (17%uint63, 46%uint63); (47%uint63, 21%uint63); (19%uint63, 46%uint63); (51%uint63, 26%uint63); (22%uint63, 13%uint63); (25%uint63, 46%uint63); (6%uint63, 32%uint63); (27%uint63, 13%uint63); (28%uint63, 13%uint63); (51%uint63, 36%uint63); (30%uint63, 46%uint63); (6%uint63, 33%uint63); (6%uint63, 34%uint63); (6%uint63, 35%uint63); (51%uint63, 38%uint63); (4%uint63, 58%uint63); (50%uint63, 46%uint63); (52%uint63, 46%uint63); (54%uint63, 46%uint63); (40%uint63, 46%uint63); (37%uint63, 46%uint63); (51%uint63, 38%uint63); (37%uint63, 46%uint63); (6%uint63, 45%uint63); (39%uint63, 13%uint63); (6%uint63, 42%uint63); (44%uint63, 46%uint63); (6%uint63, 59%uint63); (43%uint63, 13%uint63); (54%uint63, 46%uint63); (4%uint63, 58%uint63); (6%uint63, 55%uint63); (49%uint63, 13%uint63); (6%uint63, 59%uint63); (60%uint63, 13%uint63); (6%uint63, 56%uint63); (61%uint63, 13%uint63); (49%uint63, 13%uint63); (62%uint63, 13%uint63); (48%uint63, 46%uint63); (53%uint63, 46%uint63); (29%uint63, 16%uint63); (4%uint63, 58%uint63); (54%uint63, 46%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (57%uint63, 46%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 33%uint63); (5%uint63, 55%uint63); (7%uint63, 10%uint63); (8%uint63, 14%uint63); (6%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (19%uint63, 55%uint63); (11%uint63, 55%uint63); (21%uint63, 16%uint63); (23%uint63, 55%uint63); (24%uint63, 55%uint63); (15%uint63, 55%uint63); (34%uint63, 18%uint63); (17%uint63, 55%uint63); (43%uint63, 22%uint63); (20%uint63, 55%uint63); (25%uint63, 14%uint63); (45%uint63, 28%uint63); (6%uint63, 26%uint63); (27%uint63, 55%uint63); (29%uint63, 14%uint63); (30%uint63, 14%uint63); (6%uint63, 31%uint63); (41%uint63, 55%uint63); (54%uint63, 38%uint63); (32%uint63, 55%uint63); (6%uint63, 35%uint63); (6%uint63, 36%uint63); (49%uint63, 55%uint63); (54%uint63, 40%uint63); (61%uint63, 62%uint63); (6%uint63, 37%uint63); (50%uint63, 55%uint63); (51%uint63, 55%uint63); (47%uint63, 55%uint63); (39%uint63, 55%uint63); (54%uint63, 40%uint63); (39%uint63, 55%uint63); (46%uint63, 14%uint63); (48%uint63, 55%uint63); (6%uint63, 42%uint63); (52%uint63, 55%uint63); (6%uint63, 44%uint63); (6%uint63, 57%uint63); (56%uint63, 14%uint63); (56%uint63, 14%uint63); (30%uint63, 14%uint63); (30%uint63, 14%uint63); (30%uint63, 14%uint63); (56%uint63, 14%uint63); (52%uint63, 55%uint63); (6%uint63, 53%uint63); (61%uint63, 62%uint63); (6%uint63, 57%uint63); (51%uint63, 55%uint63); (59%uint63, 16%uint63); (6%uint63, 26%uint63); (58%uint63, 55%uint63); (7%uint63, 60%uint63); (61%uint63, 62%uint63); (51%uint63, 55%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 38%uint63); (5%uint63, 49%uint63); (8%uint63, 10%uint63); (9%uint63, 11%uint63); (6%uint63, 12%uint63); (29%uint63, 16%uint63); (6%uint63, 14%uint63); (6%uint63, 15%uint63); (7%uint63, 49%uint63); (13%uint63, 49%uint63); (20%uint63, 49%uint63); (41%uint63, 18%uint63); (23%uint63, 49%uint63); (24%uint63, 49%uint63); (17%uint63, 49%uint63); (47%uint63, 21%uint63); (19%uint63, 49%uint63); (48%uint63, 25%uint63); (22%uint63, 11%uint63); (26%uint63, 49%uint63); (6%uint63, 31%uint63); (27%uint63, 11%uint63); (28%uint63, 11%uint63); (30%uint63, 49%uint63); (63%uint63, 33%uint63); (6%uint63, 34%uint63); (6%uint63, 35%uint63); (6%uint63, 32%uint63); (63%uint63, 36%uint63); (50%uint63, 49%uint63); (39%uint63, 49%uint63); (37%uint63, 49%uint63); (51%uint63, 49%uint63); (52%uint63, 49%uint63); (37%uint63, 49%uint63); (63%uint63, 36%uint63); (4%uint63, 38%uint63); (40%uint63, 11%uint63); (6%uint63, 57%uint63); (6%uint63, 42%uint63); (44%uint63, 49%uint63); (53%uint63, 49%uint63); (46%uint63, 11%uint63); (55%uint63, 49%uint63); (6%uint63, 57%uint63); (6%uint63, 43%uint63); (6%uint63, 45%uint63); (4%uint63, 38%uint63); (58%uint63, 11%uint63); (59%uint63, 11%uint63); (60%uint63, 11%uint63); (56%uint63, 11%uint63); (29%uint63, 16%uint63); (56%uint63, 11%uint63); (6%uint63, 57%uint63); (52%uint63, 49%uint63); (6%uint63, 61%uint63); (6%uint63, 62%uint63); (6%uint63, 62%uint63); (52%uint63, 49%uint63); (52%uint63, 49%uint63); (6%uint63, 45%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 40%uint63); (5%uint63, 56%uint63); (7%uint63, 10%uint63); (8%uint63, 14%uint63); (6%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (19%uint63, 56%uint63); (11%uint63, 56%uint63); (21%uint63, 16%uint63); (24%uint63, 56%uint63); (26%uint63, 56%uint63); (15%uint63, 56%uint63); (33%uint63, 18%uint63); (17%uint63, 56%uint63); (43%uint63, 22%uint63); (20%uint63, 56%uint63); (23%uint63, 14%uint63); (45%uint63, 27%uint63); (6%uint63, 25%uint63); (30%uint63, 56%uint63); (6%uint63, 31%uint63); (28%uint63, 14%uint63); (41%uint63, 56%uint63); (29%uint63, 14%uint63); (32%uint63, 56%uint63); (6%uint63, 34%uint63); (6%uint63, 35%uint63); (48%uint63, 37%uint63); (49%uint63, 56%uint63); (48%uint63, 39%uint63); (6%uint63, 36%uint63); (50%uint63, 56%uint63); (51%uint63, 56%uint63); (47%uint63, 56%uint63); (38%uint63, 56%uint63); (48%uint63, 39%uint63); (38%uint63, 56%uint63); (4%uint63, 40%uint63); (46%uint63, 14%uint63); (53%uint63, 56%uint63); (6%uint63, 42%uint63); (55%uint63, 56%uint63); (6%uint63, 44%uint63); (6%uint63, 57%uint63); (52%uint63, 14%uint63); (6%uint63, 54%uint63); (60%uint63, 14%uint63); (61%uint63, 14%uint63); (62%uint63, 14%uint63); (6%uint63, 57%uint63); (59%uint63, 14%uint63); (55%uint63, 56%uint63); (59%uint63, 14%uint63); (4%uint63, 40%uint63); (51%uint63, 56%uint63); (63%uint63, 16%uint63); (6%uint63, 57%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (6%uint63, 25%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (8%uint63, 22%uint63); (3%uint63, 6%uint63); (3%uint63, 7%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (46%uint63, 26%uint63); (4%uint63, 5%uint63); (62%uint63, 30%uint63); (3%uint63, 9%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (3%uint63, 11%uint63); (3%uint63, 12%uint63); (3%uint63, 13%uint63); (3%uint63, 18%uint63); (63%uint63, 45%uint63); (3%uint63, 21%uint63); (3%uint63, 21%uint63); (63%uint63, 45%uint63); (23%uint63, 22%uint63); (10%uint63, 5%uint63); (27%uint63, 22%uint63); (28%uint63, 22%uint63); (29%uint63, 22%uint63); (14%uint63, 5%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (31%uint63, 22%uint63); (17%uint63, 5%uint63); (35%uint63, 22%uint63); (36%uint63, 22%uint63); (37%uint63, 22%uint63); (19%uint63, 5%uint63); (20%uint63, 5%uint63); (20%uint63, 5%uint63); (3%uint63, 43%uint63); (3%uint63, 44%uint63); (3%uint63, 47%uint63); (38%uint63, 5%uint63); (39%uint63, 5%uint63); (51%uint63, 26%uint63); (52%uint63, 26%uint63); (37%uint63, 22%uint63); (40%uint63, 5%uint63); (55%uint63, 26%uint63); (3%uint63, 53%uint63); (3%uint63, 54%uint63); (3%uint63, 56%uint63); (48%uint63, 5%uint63); (49%uint63, 5%uint63); (58%uint63, 26%uint63); (59%uint63, 26%uint63); (50%uint63, 5%uint63); (59%uint63, 26%uint63); (3%uint63, 56%uint63); (57%uint63, 5%uint63); (57%uint63, 5%uint63); (63%uint63, 34%uint63); (63%uint63, 34%uint63); (40%uint63, 5%uint63); (40%uint63, 5%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_067_00 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_1RE1LB_1RA0RF_---0RG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_1LE1RB_1LA0LF_---0LG_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_01 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_1RE1LB_1RB0RF_---0RG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_1LE1RB_1LB0LF_---0LG_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_02 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RF1LD_0LE0LB_1LB0RA_---0LG_1RG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LF1RD_0RE0RB_1RB0LA_---0RG_1LG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_03 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RF1LD_0LE0LB_1LB0RA_---1RG_1RG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LF1RD_0RE0RB_1RB0LA_---1LG_1LG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_04 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD0RA_0RE1RG_1RF1RA_1LB0LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RF_1LD0LA_0LE1LG_1LF1LA_1RB0RF_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_05 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RE0LD_1LB0RC_0RG0RA_1LC1LA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RF_1LE0RD_1RB0LC_0LG0LA_1RC1RA_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_06 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RE0LD_1LB0RC_0RG0RA_1LC1LA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RF_1LE0RD_1RB0LC_0LG0LA_1RC1RA_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_07 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RA0LD_1RE0LD_0RF0RE_0LB0RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LA_1LA0RD_1LE0RD_0LF0LE_0RB0LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_1LE0RD_1RF0LC_0RG0RA_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_1RE0LD_1LF0RC_0LG0LA_---1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_09 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_1LE0RD_1RF0LC_0RG0RA_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_1RE0LD_1LF0RC_0LG0LA_---1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RA0LD_0RB1LE_0LA0LC_0RD1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LA0RD_0LB1RE_0RA0RC_0LD1LG_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LB_0LE0LC_1RF1LF_0RA0RF_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RB_0RE0RC_1LF1RF_0LA0LF_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_12 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RF1LD_1LE0RA_1LF0LE_1RD1LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LF1RD_1RE0LA_1RF0RE_1LD1RD_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_13 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LB1LG_---1RF_1LB0RF_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LE0RD_1RB1RG_---1LF_1RB0LF_1RD0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_14 : ~halts (TM_from_str "1RB1RC_1RC---_0RD1RA_1LE0RD_0LF1LG_0LA0LG_0RC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC---_0LD1LA_1RE0LD_0RF1RG_0RA0RG_0LC1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_15 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_1LE0LE_0LA0LC_0RG1RF_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_1RE0RE_0RA0RC_0LG1LF_0LA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_16 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LG_0RE0RG_1LF0RA_1LG0LC_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0RG_0LE0LG_1RF0LA_1RG0RC_0RA1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_17 : ~halts (TM_from_str "1RB1RC_1RC0LA_1LD1RD_0RB0LE_1LF1LB_1RG1RB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC0RA_1RD1LD_0LB0RE_1RF1RB_1LG1LB_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_18 : ~halts (TM_from_str "1RB1RC_1RC0LA_1LD1RD_1RA0LE_1LF1LB_1RG1RB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC0RA_1RD1LD_1LA0RE_1RF1RB_1LG1LB_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_19 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RG_1RE1RF_1LF1LB_0LA0LB_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LG_1LE1LF_1RF1RB_0RA0RB_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_20 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_1RE1LF_---1RF_1LD0LG_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0RB0LC_1RD1LG_1LE1RF_---1LF_1RD0RG_1RF0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_21 : ~halts (TM_from_str "1RB1RD_0LC---_1RF1LD_1LE0LC_1LC0RE_1RG1RE_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0RC---_1LF1RD_1RE0RC_1RC0LE_1LG1LE_1LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_22 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LD1LC_1LE0LA_0RF0RE_1RG1LA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0RC0LA_0RD1RC_1RE0RA_0LF0LE_1LG1RA_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_23 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RC0RD_0RE0LG_1LF1LB_1LA0LB_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0RC0LA_1LC0LD_0LE0RG_1RF1RB_1RA0RB_---1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_067_24 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA1LD_0LB0RG_1RF---_1RC0RC_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA1RD_0RB0LG_1LF---_1LC0LC_0LA0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_25 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RC_1RE1LG_1LF1RF_1RB0LG_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LC_1LE1RG_1RF1LF_1LB0RG_0RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_26 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RG_1RE0LA_1LF0RB_1LC0LE_0LD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LG_1LE0RA_1RF0LB_1RC0RE_0RD0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_27 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LC_1LE0RF_0LF0RA_1RG0LC_1RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RC_1RE0LF_0RF0LA_1LG0RC_1LE1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_28 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LE_1LC0RE_0LA1LF_1RG1LC_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RE_1RC0LE_0RA1RF_1LG1RC_0LA0LF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_29 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD1RG_1RE1LE_1LF0RE_1RA1LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RB_0RD1LG_1LE1RE_1RF0LE_1LA1RB_---1LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_30 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RF_0LE0RF_1RA0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LF_0RE0LF_1LA0RC_0LA1LG_0LF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_31 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RF_0LE0RF_1RA0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LF_0RE0LF_1LA0RC_0LA1LG_1RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_32 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RF_0LE0RF_1RE0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LF_0RE0LF_1LE0RC_0LA1LG_0LF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_33 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RF_0LE0RF_1RE0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LF_0RE0LF_1LE0RC_0LA1LG_1RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_34 : ~halts (TM_from_str "1RB1RD_0RC0LF_0RD---_1RE0RA_1LF0RD_1RA1LG_1LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RF_0LD---_1LE0LA_1RF0LD_1LA1RG_1RE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_35 : ~halts (TM_from_str "1RB1RD_0RC0LF_0RD---_1RE0RA_1LF0RD_1RE1LG_1LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RF_0LD---_1LE0LA_1RF0LD_1LE1RG_1RE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_36 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE0RF_1RA0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD1LF_0RE0LF_1LA0RC_0LA1LG_0LF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_37 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE0RF_1RA0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD1LF_0RE0LF_1LA0RC_0LA1LG_1RA---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_38 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE0RF_1RE0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD1LF_0RE0LF_1LE0RC_0LA1LG_0LF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_39 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE0RF_1RE0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD1LF_0RE0LF_1LE0RC_0LA1LG_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_40 : ~halts (TM_from_str "1RB1RD_0RC0RF_0LD1RG_1LE---_0RA0LF_0LE0LG_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LF_0RD1LG_1RE---_0LA0RF_0RE0RG_1LA0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_41 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0LE_1RE0RB_1LC0LF_0LE1LA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0RE_1LE0LB_1RC0RF_0RE1RA_0LE---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_42 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_1LE---_1RC0LB_0LA0RG_0LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1RF_0RD1LA_1RE---_1LC0RB_0RA0LG_0RB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_43 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_1LE---_1RC0LB_0LA0RG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1RF_0RD1LA_1RE---_1LC0RB_0RA0LG_0RD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_44 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD---_1LE1RD_1RG0LF_1LG0RE_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD---_1RE1LD_1LG0RF_1RG0LE_0RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_45 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0LD_1LE---_0LG0LF_0RB0RG_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD0RD_1RE---_0RG0RF_0LB0LG_1LF1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_46 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0LD_1LE---_1RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD0RD_1RE---_1LB0LF_1LE1RG_0RF0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_47 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RA0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LA0RC_0LA1LG_0LF---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_48 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RA0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LA0RC_0LA1LG_1RA---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_49 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RA0LC_0RA1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LA0RC_0LA1LG_1RB---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_50 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RE0LC_0RA1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LE0RC_0LA1LG_0LF---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_51 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RE0LC_0RA1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LE0RC_0LA1LG_1RA---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_52 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD1RF_0LE0RF_1RE0LC_0RA1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD1LF_0RE0LF_1LE0RC_0LA1LG_1RB---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_53 : ~halts (TM_from_str "1RB1RD_0RC1RG_1RD0LF_1RE1LF_1LC0RA_0LE0LC_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC1LG_1LD0RF_1LE1RF_1RC0LA_0RE0RC_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_54 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD0LC_1LE1RA_0RF0LE_1RG---_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD0RC_1RE1LA_0LF0RE_1LG---_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_55 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0LD_1LE0RC_1LF0LA_1RG1LC_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC---_1RF0RD_1RE0LC_1RF0RA_1LG1RC_0LA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_56 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1LD_1LE0LC_1LC0RE_1RG1RE_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC---_1LF1RD_1RE0RC_1RC0LE_1LG1LE_1LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_57 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_1RE0RC_0LG0RF_---1RG_0RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RB_1LE0LC_0RG0LF_---1LG_0LC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_58 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_1RG0LE_---1RF_0RC0RF_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RB_1LG0RE_---1LF_0LC0LF_0RF0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_59 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RG0LD_1LE1RF_1RF1LB_1LG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LG0RD_1RE1LF_1LF1RB_1RG1LC_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_60 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RC1RG_0LD0RF_1LC0LG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LC1LG_0RD0LF_1RC0RG_1RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_61 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_0RA0RC_0LF0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LF_0LA0LC_0RF0LG_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_62 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_0RA0RD_0LF0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LF_0LA0LD_0RF0LG_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_63 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_0RA0RD_0LF0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LF_0LA0LD_0RF0LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_64 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_1RF0RC_0LF0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LF_1LF0LC_0RF0LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_65 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_1RF0RD_0LF0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LF_1LF0LD_0RF0LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_66 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RG_0RF0RD_1RB---_0LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA0LG_0LF0LD_1LB---_0RG0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_67 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD0LB_1LE0LD_1RF0RG_1RA0RE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD0RB_1RE0RD_1LF0LG_1LA0LE_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_68 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD1LB_0RE0LC_---1RA_1LG0RA_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD1RB_0LE0RC_---1LA_1RG0LA_1LA1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_69 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_0LA1LF_0RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_0RA1RF_0LA0LG_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_70 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_0LA1LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_0RA1RF_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_71 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_0LA1RD_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_0RA1LD_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_72 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_0LB1LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_0RB1RF_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_73 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_0LB1RD_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_0RB1LD_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_74 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1LA1LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1RA1RF_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_75 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1LA1RD_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1RA1LD_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_76 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1RF1LF_0RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1LF1RF_0LA0LG_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_77 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1RF1LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1LF1RF_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_78 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1RF1RD_0RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1LF1LD_0LA0LG_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_79 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1RF1RD_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1LF1LD_0LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_80 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE0RB_1RG1LF_0RA0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE0LB_1LG1RF_0LA0LE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_81 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE1LG_---1RA_1LG0RA_1RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_1LE1RG_---1LA_1RG0LA_1LE1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_82 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE0RB_1RF1LF_0RA---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE0LB_1LF1RF_0LA---_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_83 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE0RB_1RF1RD_0RA---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE0LB_1LF1LD_0LA---_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_067_84 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0LD_1LB0RF_---1RD_0RA0RC_1LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0RD_1RB0LF_---1LD_0LA0LC_1RD1LD") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_85 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE1LD_0LB0RA_1RA0RF_1RB---_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE1RD_0RB0LA_1LA0LF_1LB---_1RD0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_86 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE1LD_0LB0RA_1RA1RF_0LD---_1LD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE1RD_0RB0LA_1LA1LF_0RD---_1RD0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_87 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LC_0LE1LB_1RF0RA_1RE0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RC_0RE1RB_1LF0LA_1LE0LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_88 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LC_0LE1LB_1RF0RA_1RE0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RC_0RE1RB_1LF0LA_1LE0LG_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_89 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LB_1RE0LC_0RF1LF_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RB_1LE0RC_0LF1RF_0RB1LG_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_90 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LB_1RE0LC_0RF1RD_0LB0RG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RB_1LE0RC_0LF1LD_0RB0LG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_91 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LB_1RE0LC_0RF1RD_0LB1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RB_1LE0RC_0LF1LD_0RB1LG_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_92 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RD0LC_0LE1RG_1LF1RF_0LB0LF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_0LD0RC_0RE1LG_1RF1LF_0RB0RF_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_93 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LA0LB_1RE0RG_1LF1RB_1LB1LF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RA0RB_1LE0LG_1RF1LB_1RB1RF_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_94 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LA0LC_0RF0RE_1RF0RE_1LG1RC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RA0RC_0LF0LE_1LF0LE_1RG1LC_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_067_95 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LA0LC_0RG0RE_1RF0RE_1LG1RC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RA0RC_0LG0LE_1LF0LE_1RG1LC_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_96 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1RE0LD_0RF0LD_0RG---_1LG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA0RB_1LE0RD_0LF0RD_0LG---_1RG1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_97 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1RE0LD_0RF1LA_0RG---_1LG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA0RB_1LE0RD_0LF1RA_0LG---_1RG1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_067_98 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1RE0LD_0RG0LF_1LF1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA0RB_1LE0RD_0LG0RF_1RF1RA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_067_99 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LB_0RG0RE_1LF1LE_0LB0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RB_0LG0LE_1RF1RE_0RB0RE_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
