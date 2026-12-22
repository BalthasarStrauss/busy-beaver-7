(* FAR7_034.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 34/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (20%uint63, 37%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (40%uint63, 3%uint63); (41%uint63, 4%uint63); (45%uint63, 5%uint63); (46%uint63, 6%uint63); (47%uint63, 7%uint63); (53%uint63, 8%uint63); (54%uint63, 9%uint63); (55%uint63, 10%uint63); (55%uint63, 10%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (49%uint63, 32%uint63); (56%uint63, 32%uint63); (11%uint63, 48%uint63); (11%uint63, 50%uint63); (56%uint63, 32%uint63); (56%uint63, 32%uint63); (56%uint63, 32%uint63); (11%uint63, 57%uint63); (11%uint63, 58%uint63); (11%uint63, 59%uint63); (41%uint63, 38%uint63); (11%uint63, 25%uint63); (41%uint63, 39%uint63); (61%uint63, 35%uint63); (56%uint63, 32%uint63); (11%uint63, 62%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 25%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (61%uint63, 35%uint63); (11%uint63, 28%uint63); (41%uint63, 52%uint63); (41%uint63, 52%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (15%uint63, 30%uint63); (16%uint63, 31%uint63); (17%uint63, 32%uint63); (21%uint63, 33%uint63); (22%uint63, 34%uint63); (23%uint63, 35%uint63); (27%uint63, 36%uint63); (28%uint63, 37%uint63); (28%uint63, 37%uint63); (11%uint63, 13%uint63); (11%uint63, 14%uint63); (39%uint63, 3%uint63); (40%uint63, 4%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (46%uint63, 5%uint63); (47%uint63, 6%uint63); (48%uint63, 7%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (53%uint63, 8%uint63); (54%uint63, 9%uint63); (55%uint63, 10%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (55%uint63, 10%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (15%uint63, 30%uint63); (50%uint63, 32%uint63); (11%uint63, 42%uint63); (11%uint63, 49%uint63); (52%uint63, 32%uint63); (40%uint63, 38%uint63); (52%uint63, 32%uint63); (52%uint63, 32%uint63); (52%uint63, 32%uint63); (11%uint63, 58%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (40%uint63, 41%uint63); (11%uint63, 57%uint63); (52%uint63, 32%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (23%uint63, 35%uint63); (48%uint63, 56%uint63); (40%uint63, 43%uint63); (40%uint63, 44%uint63); (40%uint63, 45%uint63); (48%uint63, 56%uint63); (40%uint63, 51%uint63); (40%uint63, 51%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (5%uint63, 6%uint63); (11%uint63, 4%uint63); (16%uint63, 10%uint63); (32%uint63, 8%uint63); (30%uint63, 12%uint63); (9%uint63, 62%uint63); (42%uint63, 14%uint63); (33%uint63, 13%uint63); (26%uint63, 18%uint63); (15%uint63, 62%uint63); (46%uint63, 17%uint63); (57%uint63, 22%uint63); (48%uint63, 20%uint63); (51%uint63, 19%uint63); (21%uint63, 62%uint63); (40%uint63, 29%uint63); (43%uint63, 28%uint63); (57%uint63, 24%uint63); (53%uint63, 36%uint63); (51%uint63, 23%uint63); (48%uint63, 25%uint63); (57%uint63, 27%uint63); (48%uint63, 37%uint63); (53%uint63, 50%uint63); (31%uint63, 62%uint63); (48%uint63, 38%uint63); (43%uint63, 49%uint63); (26%uint63, 47%uint63); (39%uint63, 62%uint63); (51%uint63, 41%uint63); (32%uint63, 34%uint63); (32%uint63, 35%uint63); (42%uint63, 44%uint63); (42%uint63, 45%uint63); (26%uint63, 58%uint63); (53%uint63, 50%uint63); (53%uint63, 50%uint63); (33%uint63, 56%uint63); (52%uint63, 62%uint63); (57%uint63, 27%uint63); (60%uint63, 62%uint63); (54%uint63, 62%uint63); (48%uint63, 20%uint63); (48%uint63, 20%uint63); (15%uint63, 62%uint63); (43%uint63, 28%uint63); (15%uint63, 62%uint63); (43%uint63, 49%uint63); (26%uint63, 58%uint63); (32%uint63, 59%uint63); (51%uint63, 55%uint63); (52%uint63, 62%uint63); (51%uint63, 63%uint63); (57%uint63, 61%uint63); (57%uint63, 22%uint63); (60%uint63, 62%uint63); (43%uint63, 28%uint63); (42%uint63, 45%uint63); (33%uint63, 56%uint63); (48%uint63, 38%uint63); (30%uint63, 12%uint63); (57%uint63, 27%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 3%uint63); (4%uint63, 7%uint63); (10%uint63, 5%uint63); (30%uint63, 9%uint63); (16%uint63, 11%uint63); (8%uint63, 55%uint63); (27%uint63, 12%uint63); (31%uint63, 14%uint63); (44%uint63, 15%uint63); (13%uint63, 60%uint63); (24%uint63, 19%uint63); (40%uint63, 20%uint63); (56%uint63, 18%uint63); (54%uint63, 23%uint63); (42%uint63, 22%uint63); (17%uint63, 60%uint63); (56%uint63, 21%uint63); (54%uint63, 26%uint63); (47%uint63, 28%uint63); (37%uint63, 36%uint63); (54%uint63, 32%uint63); (51%uint63, 41%uint63); (42%uint63, 35%uint63); (25%uint63, 60%uint63); (56%uint63, 43%uint63); (42%uint63, 45%uint63); (29%uint63, 55%uint63); (47%uint63, 58%uint63); (31%uint63, 63%uint63); (30%uint63, 33%uint63); (30%uint63, 34%uint63); (42%uint63, 49%uint63); (44%uint63, 38%uint63); (44%uint63, 39%uint63); (59%uint63, 41%uint63); (24%uint63, 57%uint63); (48%uint63, 60%uint63); (42%uint63, 22%uint63); (42%uint63, 22%uint63); (13%uint63, 60%uint63); (24%uint63, 57%uint63); (13%uint63, 60%uint63); (54%uint63, 32%uint63); (46%uint63, 55%uint63); (59%uint63, 41%uint63); (31%uint63, 63%uint63); (50%uint63, 60%uint63); (56%uint63, 52%uint63); (59%uint63, 41%uint63); (56%uint63, 43%uint63); (61%uint63, 60%uint63); (54%uint63, 32%uint63); (31%uint63, 63%uint63); (53%uint63, 55%uint63); (27%uint63, 12%uint63); (30%uint63, 62%uint63); (47%uint63, 28%uint63); (47%uint63, 58%uint63); (61%uint63, 60%uint63); (27%uint63, 12%uint63); (56%uint63, 52%uint63); (44%uint63, 39%uint63); (54%uint63, 23%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 7%uint63); (3%uint63, 8%uint63); (3%uint63, 11%uint63); (9%uint63, 10%uint63); (26%uint63, 18%uint63); (27%uint63, 19%uint63); (3%uint63, 14%uint63); (12%uint63, 13%uint63); (46%uint63, 22%uint63); (3%uint63, 16%uint63); (15%uint63, 17%uint63); (46%uint63, 28%uint63); (3%uint63, 20%uint63); (46%uint63, 37%uint63); (21%uint63, 29%uint63); (30%uint63, 24%uint63); (31%uint63, 25%uint63); (46%uint63, 50%uint63); (3%uint63, 23%uint63); (43%uint63, 32%uint63); (46%uint63, 50%uint63); (39%uint63, 33%uint63); (40%uint63, 34%uint63); (3%uint63, 44%uint63); (3%uint63, 45%uint63); (43%uint63, 51%uint63); (38%uint63, 42%uint63); (3%uint63, 60%uint63); (3%uint63, 61%uint63); (52%uint63, 47%uint63); (48%uint63, 35%uint63); (49%uint63, 36%uint63); (56%uint63, 53%uint63); (57%uint63, 54%uint63); (43%uint63, 51%uint63); (3%uint63, 23%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (57%uint63, 54%uint63); (55%uint63, 42%uint63); (3%uint63, 61%uint63); (27%uint63, 19%uint63); (27%uint63, 19%uint63); (3%uint63, 63%uint63); (62%uint63, 41%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (43%uint63, 51%uint63); (52%uint63, 47%uint63); (3%uint63, 14%uint63); (58%uint63, 29%uint63); (59%uint63, 29%uint63); (3%uint63, 23%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 23%uint63); (3%uint63, 23%uint63); (46%uint63, 22%uint63); (46%uint63, 22%uint63); (3%uint63, 16%uint63); (27%uint63, 19%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 7%uint63); (3%uint63, 8%uint63); (9%uint63, 10%uint63); (3%uint63, 11%uint63); (32%uint63, 18%uint63); (33%uint63, 19%uint63); (3%uint63, 14%uint63); (12%uint63, 13%uint63); (47%uint63, 22%uint63); (3%uint63, 16%uint63); (15%uint63, 17%uint63); (47%uint63, 24%uint63); (3%uint63, 20%uint63); (47%uint63, 37%uint63); (21%uint63, 27%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (47%uint63, 44%uint63); (3%uint63, 23%uint63); (46%uint63, 36%uint63); (47%uint63, 63%uint63); (46%uint63, 54%uint63); (38%uint63, 30%uint63); (39%uint63, 31%uint63); (40%uint63, 43%uint63); (52%uint63, 50%uint63); (53%uint63, 51%uint63); (48%uint63, 28%uint63); (49%uint63, 29%uint63); (3%uint63, 57%uint63); (3%uint63, 58%uint63); (3%uint63, 11%uint63); (3%uint63, 11%uint63); (45%uint63, 42%uint63); (46%uint63, 54%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 59%uint63); (53%uint63, 62%uint63); (60%uint63, 41%uint63); (55%uint63, 43%uint63); (46%uint63, 54%uint63); (3%uint63, 14%uint63); (3%uint63, 11%uint63); (3%uint63, 58%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (21%uint63, 27%uint63); (21%uint63, 27%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (45%uint63, 61%uint63); (3%uint63, 59%uint63); (53%uint63, 62%uint63); (33%uint63, 19%uint63); (33%uint63, 19%uint63); (47%uint63, 63%uint63); (3%uint63, 16%uint63); (60%uint63, 56%uint63); (21%uint63, 27%uint63); (46%uint63, 54%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 7%uint63); (3%uint63, 8%uint63); (10%uint63, 9%uint63); (3%uint63, 11%uint63); (28%uint63, 17%uint63); (29%uint63, 18%uint63); (12%uint63, 13%uint63); (3%uint63, 14%uint63); (48%uint63, 22%uint63); (3%uint63, 16%uint63); (15%uint63, 19%uint63); (48%uint63, 23%uint63); (3%uint63, 20%uint63); (48%uint63, 34%uint63); (35%uint63, 24%uint63); (36%uint63, 25%uint63); (21%uint63, 27%uint63); (48%uint63, 46%uint63); (3%uint63, 26%uint63); (47%uint63, 37%uint63); (47%uint63, 57%uint63); (39%uint63, 30%uint63); (40%uint63, 31%uint63); (48%uint63, 58%uint63); (38%uint63, 44%uint63); (3%uint63, 42%uint63); (3%uint63, 43%uint63); (52%uint63, 32%uint63); (53%uint63, 33%uint63); (54%uint63, 49%uint63); (55%uint63, 50%uint63); (47%uint63, 57%uint63); (3%uint63, 11%uint63); (3%uint63, 11%uint63); (51%uint63, 41%uint63); (3%uint63, 26%uint63); (3%uint63, 63%uint63); (3%uint63, 63%uint63); (53%uint63, 45%uint63); (29%uint63, 18%uint63); (29%uint63, 18%uint63); (56%uint63, 44%uint63); (55%uint63, 50%uint63); (47%uint63, 57%uint63); (3%uint63, 11%uint63); (3%uint63, 59%uint63); (60%uint63, 27%uint63); (61%uint63, 27%uint63); (3%uint63, 63%uint63); (3%uint63, 16%uint63); (3%uint63, 16%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 26%uint63); (51%uint63, 62%uint63); (47%uint63, 57%uint63); (29%uint63, 18%uint63); (3%uint63, 26%uint63); (3%uint63, 26%uint63); (53%uint63, 45%uint63); (48%uint63, 23%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (2%uint63, 9%uint63); (5%uint63, 6%uint63); (2%uint63, 10%uint63); (2%uint63, 12%uint63); (7%uint63, 8%uint63); (2%uint63, 15%uint63); (11%uint63, 13%uint63); (25%uint63, 18%uint63); (26%uint63, 19%uint63); (2%uint63, 17%uint63); (44%uint63, 21%uint63); (14%uint63, 16%uint63); (2%uint63, 22%uint63); (59%uint63, 29%uint63); (20%uint63, 30%uint63); (59%uint63, 45%uint63); (27%uint63, 23%uint63); (28%uint63, 24%uint63); (2%uint63, 38%uint63); (40%uint63, 39%uint63); (59%uint63, 58%uint63); (36%uint63, 31%uint63); (37%uint63, 32%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 12%uint63); (2%uint63, 12%uint63); (57%uint63, 53%uint63); (35%uint63, 47%uint63); (42%uint63, 33%uint63); (43%uint63, 34%uint63); (48%uint63, 55%uint63); (49%uint63, 56%uint63); (2%uint63, 38%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (59%uint63, 58%uint63); (50%uint63, 41%uint63); (2%uint63, 12%uint63); (52%uint63, 46%uint63); (2%uint63, 17%uint63); (2%uint63, 17%uint63); (2%uint63, 62%uint63); (57%uint63, 53%uint63); (54%uint63, 56%uint63); (51%uint63, 47%uint63); (2%uint63, 22%uint63); (2%uint63, 22%uint63); (2%uint63, 15%uint63); (2%uint63, 38%uint63); (2%uint63, 17%uint63); (50%uint63, 60%uint63); (2%uint63, 22%uint63); (20%uint63, 30%uint63); (20%uint63, 30%uint63); (2%uint63, 12%uint63); (57%uint63, 53%uint63); (2%uint63, 62%uint63); (52%uint63, 63%uint63); (26%uint63, 19%uint63); (26%uint63, 19%uint63); (54%uint63, 56%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 6%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (12%uint63, 9%uint63); (4%uint63, 13%uint63); (4%uint63, 16%uint63); (15%uint63, 14%uint63); (35%uint63, 17%uint63); (36%uint63, 18%uint63); (4%uint63, 19%uint63); (57%uint63, 20%uint63); (24%uint63, 21%uint63); (4%uint63, 29%uint63); (57%uint63, 30%uint63); (38%uint63, 22%uint63); (39%uint63, 23%uint63); (57%uint63, 37%uint63); (52%uint63, 31%uint63); (49%uint63, 33%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (4%uint63, 40%uint63); (47%uint63, 45%uint63); (48%uint63, 46%uint63); (53%uint63, 25%uint63); (54%uint63, 26%uint63); (57%uint63, 55%uint63); (52%uint63, 41%uint63); (58%uint63, 34%uint63); (59%uint63, 56%uint63); (49%uint63, 51%uint63); (54%uint63, 32%uint63); (4%uint63, 61%uint63); (4%uint63, 62%uint63); (52%uint63, 60%uint63); (4%uint63, 13%uint63); (4%uint63, 13%uint63); (57%uint63, 55%uint63); (58%uint63, 50%uint63); (4%uint63, 16%uint63); (4%uint63, 16%uint63); (59%uint63, 56%uint63); (24%uint63, 21%uint63); (24%uint63, 21%uint63); (4%uint63, 29%uint63); (4%uint63, 29%uint63); (4%uint63, 40%uint63); (54%uint63, 44%uint63); (49%uint63, 51%uint63); (4%uint63, 13%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (52%uint63, 60%uint63); (24%uint63, 21%uint63); (4%uint63, 62%uint63); (4%uint63, 16%uint63); (4%uint63, 29%uint63); (58%uint63, 50%uint63); (36%uint63, 18%uint63); (36%uint63, 18%uint63); (59%uint63, 56%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 2%uint63); (11%uint63, 3%uint63); (31%uint63, 4%uint63); (32%uint63, 5%uint63); (33%uint63, 5%uint63); (28%uint63, 25%uint63); (29%uint63, 26%uint63); (30%uint63, 27%uint63); (9%uint63, 17%uint63); (9%uint63, 18%uint63); (9%uint63, 19%uint63); (34%uint63, 5%uint63); (35%uint63, 5%uint63); (36%uint63, 5%uint63); (44%uint63, 5%uint63); (44%uint63, 5%uint63); (10%uint63, 6%uint63); (10%uint63, 7%uint63); (10%uint63, 8%uint63); (40%uint63, 27%uint63); (41%uint63, 27%uint63); (42%uint63, 27%uint63); (43%uint63, 27%uint63); (43%uint63, 27%uint63); (31%uint63, 51%uint63); (31%uint63, 52%uint63); (31%uint63, 53%uint63); (9%uint63, 48%uint63); (9%uint63, 49%uint63); (9%uint63, 50%uint63); (9%uint63, 54%uint63); (9%uint63, 55%uint63); (9%uint63, 58%uint63); (9%uint63, 61%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (30%uint63, 45%uint63); (30%uint63, 46%uint63); (30%uint63, 47%uint63); (9%uint63, 50%uint63); (9%uint63, 50%uint63); (9%uint63, 50%uint63); (9%uint63, 50%uint63); (9%uint63, 63%uint63); (31%uint63, 59%uint63); (31%uint63, 60%uint63); (31%uint63, 60%uint63); (10%uint63, 37%uint63); (10%uint63, 38%uint63); (10%uint63, 39%uint63); (32%uint63, 12%uint63); (32%uint63, 13%uint63); (32%uint63, 14%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (30%uint63, 47%uint63); (30%uint63, 47%uint63); (10%uint63, 22%uint63); (32%uint63, 15%uint63); (32%uint63, 16%uint63); (10%uint63, 23%uint63); (10%uint63, 24%uint63); (10%uint63, 24%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (8%uint63, 3%uint63); (10%uint63, 7%uint63); (14%uint63, 21%uint63); (11%uint63, 6%uint63); (60%uint63, 12%uint63); (20%uint63, 33%uint63); (8%uint63, 9%uint63); (16%uint63, 43%uint63); (30%uint63, 15%uint63); (8%uint63, 13%uint63); (22%uint63, 45%uint63); (18%uint63, 53%uint63); (27%uint63, 24%uint63); (60%uint63, 19%uint63); (42%uint63, 17%uint63); (60%uint63, 26%uint63); (42%uint63, 23%uint63); (39%uint63, 45%uint63); (27%uint63, 28%uint63); (56%uint63, 21%uint63); (27%uint63, 29%uint63); (60%uint63, 31%uint63); (60%uint63, 34%uint63); (36%uint63, 53%uint63); (44%uint63, 45%uint63); (8%uint63, 25%uint63); (60%uint63, 37%uint63); (60%uint63, 38%uint63); (8%uint63, 32%uint63); (57%uint63, 45%uint63); (50%uint63, 53%uint63); (56%uint63, 21%uint63); (54%uint63, 45%uint63); (55%uint63, 53%uint63); (42%uint63, 48%uint63); (58%uint63, 45%uint63); (59%uint63, 45%uint63); (27%uint63, 49%uint63); (8%uint63, 35%uint63); (60%uint63, 46%uint63); (8%uint63, 47%uint63); (20%uint63, 33%uint63); (27%uint63, 51%uint63); (56%uint63, 21%uint63); (57%uint63, 45%uint63); (50%uint63, 53%uint63); (60%uint63, 31%uint63); (60%uint63, 38%uint63); (42%uint63, 41%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (20%uint63, 33%uint63); (27%uint63, 62%uint63); (42%uint63, 61%uint63); (40%uint63, 24%uint63); (27%uint63, 52%uint63); (27%uint63, 63%uint63); (27%uint63, 63%uint63); (30%uint63, 15%uint63); (60%uint63, 31%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_034_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LE0LD_0LB1LC_1RF0LD_0RA---_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RE0RD_0RB1RC_1LF0RD_0LA---_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LF1LD_1RE1LB_0RA1LF_0RD0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RF1RD_1LE1RB_0LA1RF_0LD0RD_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1LB_1RE0LC_---0RF_1RA0RA_1RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1RB_1LE0RC_---0LF_1LA0LA_1LD1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1LB_1RE0LC_---0RF_1RA0RA_1RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1RB_1LE0RC_---0LF_1LA0LA_1LE1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1LB_1RE0LC_---0RF_1RC0RA_0RE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1RB_1LE0RC_---0LF_1LC0LA_0LE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE1LD_1LE0LA_1RF0LD_---1RB_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE1RD_1RE0RA_1LF0RD_---1LB_1LD1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RF0LD_1LE0LE_0LF0LB_1RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RA_1LF0RD_1RE0RE_0RF0RB_1LA0LG_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RF0LD_1LE0LE_0LF0LB_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RA_1LF0RD_1RE0RE_0RF0RB_1LA1LG_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_08 : ~halts (TM_from_str "1RB0RC_1LC1LB_1LD0RD_1RF1LE_0LB1RG_---1RA_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RB_1RD0LD_1LF1RE_0RB1LG_---1LA_0RC0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_09 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE1LD_0LB1LF_0RA1RF_0RG0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE1RD_0RB1RF_0LA1LF_0LG0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_10 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE1LD_0LB1LF_0RA1RF_1RG0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE1RD_0RB1RF_0LA1LF_1LG0LE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_11 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0LE0LD_1RF0RA_0RF1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_0RE0RD_1LF0LA_0LF1LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_12 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RE0LD_1LB0RA_1RG0RF_---1RE_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RD_1LE0RD_1RB0LA_1LG0LF_---1LE_1RA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_13 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RE0LD_1LB0RA_1RG1RF_---0LA_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RD_1LE0RD_1RB0LA_1LG1LF_---0RA_1RA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_14 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF0LD_1LE1LB_1RC0LA_1RG1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RE_0LF0RD_1RE1RB_1LC0RA_1LG1RF_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_15 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LB_0RG0RA_0LC0LF_1LB0LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RB_0LG0LA_0RC0RF_1RB0RA_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_16 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LC_0LB1RF_1LA0LF_0RD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RC_0RB1LF_1RA0RF_0LD0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_17 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF0LD_1LE1LB_1RC0LA_1RG1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF0RD_1RE1RB_1LC0RA_1LG1LA_---1LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_18 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF1RD_0RE0LE_1LD0RF_1LG1RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF1LD_0LE0RE_1RD0LF_1RG1LA_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_19 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1RD_1RF0LE_0LC1LE_0RG0LB_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1LD_1LF0RE_0RC1RE_0LG0RB_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_20 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0LD_1LB0RF_---1RA_1RD0RG_0RF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LE0RD_1RB0LF_---1LA_1LD0LG_0LF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_21 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE1LD_0LB0LF_---0RA_0RC1LG_0LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE1RD_0RB0RF_---0LA_0LC1RG_0RB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_22 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE1LD_0LB0LF_---0RA_0RC1LG_0RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE1RD_0RB0RF_---0LA_0LC1RG_0LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_23 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE1LD_0LB0LF_0LG0RA_0RC0RE_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE1RD_0RB0RF_0RG0LA_0LC0LE_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_24 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RG1LD_0RE0LE_0RC1LF_0LB0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LB_1LG1RD_0LE0RE_0LC1RF_0RB0LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_25 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE1LD_0LC0RB_1RF0LE_0RG0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LC_1LE1RD_0RC0LB_1LF0RE_0LG0RA_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_26 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LG1LD_1LE0RE_1RF0LB_---0RA_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1RG1RD_1RE0LE_1LF0RB_---0LA_1LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_27 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RE0LD_1LE1RB_1RF0LG_---1RA_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LE0RD_1RE1LB_1LF0RG_---1LA_0LA0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_28 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RE0LD_1LE1RB_1RF0LG_---1RA_0RD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LE0RD_1RE1LB_1LF0RG_---1LA_0LD0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_29 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RE0LD_1LE1RB_1RF0LG_---1RA_1RG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LE0RD_1RE1LB_1LF0RG_---1LA_1LG0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_30 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0LD_1LE0RG_0LC0LF_0RA0LA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LF0RD_1RE0LG_0RC0RF_0LA0RA_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_31 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0LD_1LE0RG_0LC0LF_0RA0LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LF0RD_1RE0LG_0RC0RF_0LA0RA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_32 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RD1LB_---0RB_1LG0RF_1RE0RA_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LE_1LD1RB_---0LB_1RG0LF_1LE0LA_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_33 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE1LD_0LC0RB_1RF0LD_1RG---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RE1RD_0RC0LB_1LF0RD_1LG---_0LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_34 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_0RD1LE_1RB0LG_1RC---_1LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_0LD1RE_1LB0RG_1LC---_1RE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_35 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_0LE1RE_1LA0LG_1RC---_0RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1RD_0RE1LE_1RA0RG_1LC---_0LG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_36 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_0LE1RE_1LA0LG_1RC---_0RG1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1RD_0RE1LE_1RA0RG_1LC---_0LG1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_37 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_1LE0LB_0LC0RF_1RG1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1RD_1RE0RB_0RC0LF_1LG1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_38 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LD_1LE1RG_1LA1LD_---0LA_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RD_1RE1LG_1RA1RD_---0RA_0LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_39 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF1LD_1LE1RA_1LB0RB_0RD1RF_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF1RD_1RE1LA_1RB0LB_0LD1LF_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_40 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1LD_0RD0RE_1RB0LF_1LE1LD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA1RD_0LD0LE_1LB0RF_1RE1RD_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_41 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD1LD_0LB1RE_0RA0LF_1RD0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD1RD_0RB1LE_0LA0RF_1LD0RC_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_42 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD1LD_0LB1RE_0RA0LF_1RG0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD1RD_0RB1LE_0LA0RF_1LG0RC_0LE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_43 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RE0LD_1LB1LF_---1RA_0LA1LA_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LE0RD_1RB1RF_---1LA_0RA1RA_1RG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_44 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_0LE0RC_0RF0LF_1LB0RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_0RE0LC_0LF0RF_1RB0LD_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_45 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1LE0RA_0LC0LF_0RA0LA_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_1RE0LA_0RC0RF_0LA0RA_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_46 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RA0LE_1LF1LE_1LG0LC_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC---_0RD1LG_1LA0RE_1RF1RE_1RG0RC_1RD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_47 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RE_1LF1LE_1RG0LD_1RE0LC_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LE_1RF1RE_1LG0RD_1LE0RC_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_48 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0LD_1RF1LE_0RC1LC_0RA1RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0RD_1LF1RE_0LC1RC_0LA1LG_---1RC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_49 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0LD_1RF1LE_0RG1LC_0RA1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0RD_1LF1RE_0LG1RC_0LA1LE_---0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_50 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0LD_1RF1LE_1RG1LC_0RA1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0RD_1LF1RE_1LG1RC_0LA1LE_---0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_51 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0LD_1RF1LE_1RG1LC_0RA1RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0RD_1LF1RE_1LG1RC_0LA1LE_---1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_52 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LD0RD_1RF1RE_1LF---_0RA0LG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_0RD0LD_1LF1LE_1RF---_0LA0RG_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_53 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0LF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_0RF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_54 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RC1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_0LC1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_55 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1RF1LE_0LD0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1LF1RE_0RD0RF_0LA0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_56 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_0RB1LC_0RA1RG_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_0LB1RC_0LA1LG_---1RB") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_57 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_0RB1LC_0RA1RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_0LB1RC_0LA1LG_---1RC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_58 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_0RC1LC_0RA1RG_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_0LC1RC_0LA1LG_---1RB") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_59 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_0RC1LC_0RA1RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_0LC1RC_0LA1LG_---1RC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_60 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_0RG1LC_0RA1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_0LG1RC_0LA1LE_---0RD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_61 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_1RG1LC_0RA1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_1LG1RC_0LA1LE_---0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_62 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LD_1RF1LE_1RG1LC_0RA1RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RD_1LF1RE_1LG1RC_0LA1LE_---1RA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_63 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD0RA_1LE1RF_1LB1LD_0RG0LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD0LA_1RE1LF_1RB1RD_0LG0RE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_64 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD0RA_1LE1RF_1LB1LD_1RG0LE_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD0LA_1RE1LF_1RB1RD_1LG0RE_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_65 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0LD_1RF1LE_0RG1LC_0RA1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD0RD_1LF1RE_0LG1RC_0LA1LE_---0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_66 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1LA_0LE1LC_1RF0LC_0RG0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0LB_1RD1RA_0RE1RC_1LF0RC_0LG0LA_---0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_67 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD1LD_1LE0RA_0LF0LE_1LC0RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD1RD_1RE0LA_0RF0RE_1RC0LC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_68 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RD_1RF0RE_1LA---_0RA0LG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1RF_0RD0LD_1LF0LE_1RA---_0LA0RG_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_69 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RD_1RF1RE_1LF---_0RA0LG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1RF_0RD0LD_1LF1LE_1RF---_0LA0RG_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_70 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0RD1LE_0RG1LF_0LA0LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1LA_0LD1RE_0LG1RF_0RA0RF_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_71 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0RG1LE_0RG1LF_0LA0LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1LA_0LG1RE_0LG1RF_0RA0RF_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_72 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD1LD_1LE0RA_0LF0LE_1LC0RC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1LG_1LD1RD_1RE0LA_0RF0RE_1RC0LC_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_73 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD1LD_1LE0RA_0LF0LE_1LC0RC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_1LC1LG_1LD1RD_1RE0LA_0RF0RE_1RC0LC_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_74 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA1LE_1RC1RG_1LB0RF_0RE1RF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA1RE_1LC1LG_1RB0LF_0LE1LF_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_75 : ~halts (TM_from_str "1RB0RD_0LB1RC_1LA0LA_1RF1LE_0LD1LC_1RG0RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RB1LC_1RA0RA_1LF1RE_0RD1RC_1LG0LF_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_76 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_0LE1LF_0RF1RF_1RG0LA_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_0RE1RF_0LF1LF_1LG0RA_1LA1LE") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_77 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1LE0RF_1RA0LC_1RG1RD_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1RE0LF_1LA0RC_1LG1LD_1LE0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_78 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LE1LA_1RE0LF_1LD0RG_1LB0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0RA_0RE1RA_1LE0RF_1RD0LG_1RB0LA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_79 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1LD_1LE0RG_1LB0LC_0RA---_1RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1RD_1RE0LG_1RB0RC_0LA---_1LB1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_80 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LD1LC_0LE1LG_1RF0LB_0RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0RE_1RD1RC_0RE1RG_1LF0RB_0LG---_0LA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_81 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD0RC_0LE0LF_1RF0RB_1RA0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD0LC_0RE0RF_1LF0LB_1LA0LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_82 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD0RC_0LE0LF_1RF0RB_1RA0RE_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD0LC_0RE0RF_1LF0LB_1LA0LE_---1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_83 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_1RA0RF_0RG0LG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_1LA0LF_0LG0RG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_84 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_1RA0RF_0RG1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_1LA0LF_0LG1LA_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_85 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_1RA0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_1LA0LF_0LG1LA_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_86 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_1RA0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LG1LA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_87 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LD1LC_1RE0LB_1RA0RF_1RG1RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LG1LA_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_88 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD0RB_1LE1LC_1LA1LA_0RG1RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD0LB_1RE1RC_1RA1RA_0LG1LA_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_89 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LE1LD_1LC0RA_1LA0LD_1LG1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LF_1RE1RD_1RC0LA_1RA0RD_1RG1LF_---0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_90 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RD0RC_1RE1LF_1RF1RA_1LD0LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LG_0LD0LC_1LE1RF_1LF1LA_1RD0RF_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_91 : ~halts (TM_from_str "1RB0RD_0LC0RG_1LF0LD_1LE0LB_1RF0RE_1RA1RD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LG_1RF0RD_1RE0RB_1LF0LE_1LA1LD_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_92 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LC_0RE0LF_0RC0LA_1LD0LD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LA1RC_0LE0RF_0LC0RA_1RD0RD_1LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_93 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LE1LD_1LC0LA_0RF0RG_1RB1RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC1LA_1RE1RD_1RC0RA_0LF0LG_1LB1LF_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_94 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_1RE---_1LF0RA_0LA0LG_0RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC1LE_1RF1LD_1LE---_1RF0LA_0RA0RG_0LC0RB") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_034_95 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_1RE---_1LF0RA_0LA0LG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC1LE_1RF1LD_1LE---_1RF0LA_0RA0RG_0LE0RB") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_96 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD0LD_1RE0LF_1RA1LE_1LC0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0RC1LF_1RD0RD_1LE0RF_1LA1RE_1RC0LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_034_97 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RE_1LE0RB_0LA1LF_0LE0LG_0RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0LE_1RE0LB_0RA1RF_0RE0RG_0LG0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_034_98 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD0RB_1RE0LG_---1RF_0RG1RA_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD0LB_1LE0RG_---1LF_0LG1LA_0RC1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_034_99 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD0RB_1RE0LG_---1RF_1LD1RA_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD0LB_1LE0RG_---1LF_1RD1LA_0RC1RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
