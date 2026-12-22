(* FAR7_028.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 28/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (5%uint63, 6%uint63); (11%uint63, 4%uint63); (16%uint63, 10%uint63); (29%uint63, 8%uint63); (34%uint63, 12%uint63); (9%uint63, 55%uint63); (48%uint63, 15%uint63); (30%uint63, 13%uint63); (24%uint63, 18%uint63); (14%uint63, 60%uint63); (40%uint63, 17%uint63); (59%uint63, 23%uint63); (52%uint63, 21%uint63); (41%uint63, 20%uint63); (19%uint63, 60%uint63); (43%uint63, 28%uint63); (46%uint63, 26%uint63); (52%uint63, 22%uint63); (57%uint63, 33%uint63); (59%uint63, 27%uint63); (59%uint63, 32%uint63); (41%uint63, 25%uint63); (31%uint63, 60%uint63); (57%uint63, 51%uint63); (46%uint63, 47%uint63); (41%uint63, 38%uint63); (24%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 36%uint63); (52%uint63, 42%uint63); (41%uint63, 39%uint63); (24%uint63, 62%uint63); (37%uint63, 55%uint63); (48%uint63, 44%uint63); (48%uint63, 45%uint63); (30%uint63, 61%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (14%uint63, 60%uint63); (14%uint63, 60%uint63); (59%uint63, 32%uint63); (49%uint63, 60%uint63); (41%uint63, 20%uint63); (41%uint63, 20%uint63); (53%uint63, 60%uint63); (46%uint63, 47%uint63); (50%uint63, 55%uint63); (52%uint63, 58%uint63); (30%uint63, 61%uint63); (24%uint63, 62%uint63); (29%uint63, 36%uint63); (52%uint63, 42%uint63); (46%uint63, 26%uint63); (34%uint63, 12%uint63); (30%uint63, 61%uint63); (49%uint63, 60%uint63); (59%uint63, 32%uint63); (56%uint63, 55%uint63); (34%uint63, 12%uint63); (59%uint63, 23%uint63); (46%uint63, 26%uint63); (24%uint63, 62%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 24%uint63); (12%uint63, 3%uint63); (7%uint63, 31%uint63); (17%uint63, 32%uint63); (15%uint63, 34%uint63); (16%uint63, 35%uint63); (18%uint63, 33%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (25%uint63, 39%uint63); (12%uint63, 5%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (22%uint63, 41%uint63); (23%uint63, 42%uint63); (12%uint63, 6%uint63); (12%uint63, 8%uint63); (26%uint63, 46%uint63); (28%uint63, 47%uint63); (29%uint63, 48%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (51%uint63, 61%uint63); (30%uint63, 53%uint63); (12%uint63, 11%uint63); (30%uint63, 53%uint63); (12%uint63, 13%uint63); (12%uint63, 14%uint63); (12%uint63, 14%uint63); (51%uint63, 61%uint63); (45%uint63, 43%uint63); (52%uint63, 44%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (55%uint63, 49%uint63); (56%uint63, 50%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (18%uint63, 33%uint63); (56%uint63, 58%uint63); (56%uint63, 59%uint63); (56%uint63, 60%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (17%uint63, 62%uint63); (18%uint63, 33%uint63); (56%uint63, 60%uint63); (57%uint63, 35%uint63); (18%uint63, 33%uint63); (18%uint63, 33%uint63); (23%uint63, 63%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (51%uint63, 61%uint63); (45%uint63, 43%uint63); (56%uint63, 50%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (60%uint63, 4%uint63); (61%uint63, 5%uint63); (6%uint63, 22%uint63); (7%uint63, 23%uint63); (62%uint63, 8%uint63); (62%uint63, 10%uint63); (9%uint63, 31%uint63); (62%uint63, 11%uint63); (12%uint63, 32%uint63); (15%uint63, 33%uint63); (62%uint63, 13%uint63); (18%uint63, 34%uint63); (19%uint63, 35%uint63); (62%uint63, 14%uint63); (20%uint63, 36%uint63); (20%uint63, 36%uint63); (62%uint63, 16%uint63); (62%uint63, 17%uint63); (62%uint63, 17%uint63); (37%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (50%uint63, 23%uint63); (51%uint63, 23%uint63); (52%uint63, 23%uint63); (53%uint63, 23%uint63); (54%uint63, 23%uint63); (55%uint63, 23%uint63); (55%uint63, 23%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (61%uint63, 24%uint63); (61%uint63, 25%uint63); (61%uint63, 26%uint63); (61%uint63, 27%uint63); (61%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 30%uint63); (61%uint63, 30%uint63); (62%uint63, 11%uint63); (62%uint63, 11%uint63); (62%uint63, 11%uint63); (62%uint63, 11%uint63); (62%uint63, 11%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (62%uint63, 8%uint63); (62%uint63, 8%uint63); (62%uint63, 8%uint63); (62%uint63, 8%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (56%uint63, 22%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 6%uint63); (16%uint63, 3%uint63); (13%uint63, 7%uint63); (21%uint63, 5%uint63); (20%uint63, 11%uint63); (8%uint63, 6%uint63); (10%uint63, 6%uint63); (34%uint63, 9%uint63); (32%uint63, 26%uint63); (43%uint63, 14%uint63); (17%uint63, 6%uint63); (20%uint63, 22%uint63); (21%uint63, 12%uint63); (48%uint63, 33%uint63); (61%uint63, 24%uint63); (16%uint63, 15%uint63); (46%uint63, 19%uint63); (20%uint63, 25%uint63); (54%uint63, 33%uint63); (21%uint63, 18%uint63); (16%uint63, 23%uint63); (28%uint63, 6%uint63); (61%uint63, 24%uint63); (10%uint63, 6%uint63); (31%uint63, 6%uint63); (39%uint63, 6%uint63); (20%uint63, 25%uint63); (53%uint63, 47%uint63); (20%uint63, 25%uint63); (20%uint63, 25%uint63); (58%uint63, 57%uint63); (21%uint63, 27%uint63); (52%uint63, 6%uint63); (16%uint63, 23%uint63); (61%uint63, 24%uint63); (61%uint63, 24%uint63); (61%uint63, 24%uint63); (61%uint63, 24%uint63); (46%uint63, 50%uint63); (61%uint63, 24%uint63); (20%uint63, 25%uint63); (61%uint63, 24%uint63); (16%uint63, 23%uint63); (20%uint63, 25%uint63); (58%uint63, 57%uint63); (16%uint63, 23%uint63); (63%uint63, 33%uint63); (21%uint63, 29%uint63); (61%uint63, 24%uint63); (54%uint63, 33%uint63); (58%uint63, 57%uint63); (46%uint63, 62%uint63); (16%uint63, 23%uint63); (21%uint63, 30%uint63); (20%uint63, 60%uint63); (58%uint63, 57%uint63); (63%uint63, 33%uint63); (16%uint63, 23%uint63); (20%uint63, 60%uint63); (45%uint63, 6%uint63); (21%uint63, 12%uint63); (54%uint63, 33%uint63); (21%uint63, 41%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (22%uint63, 6%uint63); (7%uint63, 5%uint63); (29%uint63, 10%uint63); (8%uint63, 9%uint63); (30%uint63, 17%uint63); (33%uint63, 13%uint63); (36%uint63, 15%uint63); (11%uint63, 12%uint63); (55%uint63, 24%uint63); (37%uint63, 18%uint63); (14%uint63, 16%uint63); (55%uint63, 31%uint63); (47%uint63, 21%uint63); (55%uint63, 39%uint63); (19%uint63, 23%uint63); (7%uint63, 20%uint63); (55%uint63, 41%uint63); (58%uint63, 26%uint63); (43%uint63, 53%uint63); (55%uint63, 46%uint63); (22%uint63, 34%uint63); (27%uint63, 28%uint63); (7%uint63, 25%uint63); (48%uint63, 60%uint63); (55%uint63, 61%uint63); (58%uint63, 45%uint63); (35%uint63, 38%uint63); (22%uint63, 51%uint63); (29%uint63, 54%uint63); (7%uint63, 32%uint63); (63%uint63, 60%uint63); (22%uint63, 56%uint63); (30%uint63, 17%uint63); (58%uint63, 50%uint63); (22%uint63, 57%uint63); (22%uint63, 59%uint63); (49%uint63, 52%uint63); (7%uint63, 40%uint63); (63%uint63, 60%uint63); (7%uint63, 42%uint63); (63%uint63, 60%uint63); (36%uint63, 15%uint63); (63%uint63, 60%uint63); (55%uint63, 61%uint63); (7%uint63, 44%uint63); (22%uint63, 59%uint63); (36%uint63, 15%uint63); (58%uint63, 50%uint63); (55%uint63, 61%uint63); (30%uint63, 17%uint63); (49%uint63, 52%uint63); (11%uint63, 12%uint63); (55%uint63, 24%uint63); (29%uint63, 54%uint63); (30%uint63, 17%uint63); (30%uint63, 17%uint63); (22%uint63, 59%uint63); (30%uint63, 17%uint63); (11%uint63, 12%uint63); (7%uint63, 62%uint63); (63%uint63, 60%uint63); (36%uint63, 15%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (29%uint63, 2%uint63); (54%uint63, 3%uint63); (54%uint63, 4%uint63); (54%uint63, 5%uint63); (54%uint63, 6%uint63); (54%uint63, 7%uint63); (54%uint63, 8%uint63); (54%uint63, 9%uint63); (54%uint63, 10%uint63); (54%uint63, 10%uint63); (30%uint63, 12%uint63); (39%uint63, 21%uint63); (40%uint63, 22%uint63); (41%uint63, 23%uint63); (42%uint63, 24%uint63); (43%uint63, 25%uint63); (44%uint63, 26%uint63); (45%uint63, 27%uint63); (46%uint63, 28%uint63); (46%uint63, 28%uint63); (55%uint63, 47%uint63); (56%uint63, 48%uint63); (57%uint63, 49%uint63); (58%uint63, 50%uint63); (59%uint63, 51%uint63); (60%uint63, 52%uint63); (61%uint63, 53%uint63); (61%uint63, 53%uint63); (31%uint63, 12%uint63); (30%uint63, 13%uint63); (30%uint63, 14%uint63); (30%uint63, 15%uint63); (30%uint63, 16%uint63); (30%uint63, 17%uint63); (30%uint63, 18%uint63); (30%uint63, 19%uint63); (30%uint63, 20%uint63); (30%uint63, 20%uint63); (32%uint63, 12%uint63); (33%uint63, 12%uint63); (34%uint63, 12%uint63); (35%uint63, 12%uint63); (36%uint63, 12%uint63); (37%uint63, 12%uint63); (38%uint63, 12%uint63); (38%uint63, 12%uint63); (54%uint63, 62%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (31%uint63, 12%uint63); (54%uint63, 5%uint63); (54%uint63, 5%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 6%uint63); (7%uint63, 19%uint63); (8%uint63, 20%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (15%uint63, 21%uint63); (4%uint63, 9%uint63); (4%uint63, 10%uint63); (28%uint63, 56%uint63); (29%uint63, 57%uint63); (30%uint63, 37%uint63); (34%uint63, 38%uint63); (35%uint63, 39%uint63); (36%uint63, 40%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (4%uint63, 14%uint63); (15%uint63, 22%uint63); (15%uint63, 23%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 49%uint63); (4%uint63, 51%uint63); (4%uint63, 24%uint63); (58%uint63, 40%uint63); (60%uint63, 40%uint63); (60%uint63, 40%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (59%uint63, 57%uint63); (4%uint63, 54%uint63); (61%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 55%uint63); (36%uint63, 40%uint63); (36%uint63, 40%uint63); (15%uint63, 62%uint63); (15%uint63, 62%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (50%uint63, 21%uint63); (4%uint63, 51%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 23%uint63); (8%uint63, 24%uint63); (2%uint63, 7%uint63); (10%uint63, 25%uint63); (2%uint63, 9%uint63); (11%uint63, 26%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 31%uint63); (16%uint63, 32%uint63); (2%uint63, 15%uint63); (18%uint63, 34%uint63); (2%uint63, 17%uint63); (20%uint63, 35%uint63); (2%uint63, 19%uint63); (20%uint63, 35%uint63); (2%uint63, 19%uint63); (22%uint63, 27%uint63); (2%uint63, 30%uint63); (37%uint63, 27%uint63); (38%uint63, 27%uint63); (39%uint63, 27%uint63); (40%uint63, 27%uint63); (33%uint63, 36%uint63); (47%uint63, 52%uint63); (2%uint63, 28%uint63); (29%uint63, 24%uint63); (40%uint63, 27%uint63); (40%uint63, 27%uint63); (2%uint63, 30%uint63); (40%uint63, 27%uint63); (40%uint63, 27%uint63); (33%uint63, 41%uint63); (2%uint63, 54%uint63); (2%uint63, 56%uint63); (2%uint63, 58%uint63); (2%uint63, 60%uint63); (33%uint63, 42%uint63); (33%uint63, 43%uint63); (33%uint63, 44%uint63); (33%uint63, 45%uint63); (33%uint63, 46%uint63); (33%uint63, 46%uint63); (2%uint63, 13%uint63); (47%uint63, 61%uint63); (47%uint63, 62%uint63); (47%uint63, 63%uint63); (47%uint63, 63%uint63); (40%uint63, 27%uint63); (2%uint63, 48%uint63); (53%uint63, 24%uint63); (2%uint63, 49%uint63); (55%uint63, 24%uint63); (2%uint63, 50%uint63); (57%uint63, 24%uint63); (2%uint63, 51%uint63); (59%uint63, 24%uint63); (40%uint63, 27%uint63); (40%uint63, 27%uint63); (40%uint63, 27%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (16%uint63, 6%uint63); (18%uint63, 7%uint63); (2%uint63, 35%uint63); (19%uint63, 8%uint63); (20%uint63, 9%uint63); (4%uint63, 38%uint63); (5%uint63, 39%uint63); (10%uint63, 40%uint63); (11%uint63, 41%uint63); (48%uint63, 22%uint63); (59%uint63, 31%uint63); (59%uint63, 33%uint63); (59%uint63, 34%uint63); (59%uint63, 36%uint63); (59%uint63, 36%uint63); (16%uint63, 6%uint63); (53%uint63, 21%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (47%uint63, 54%uint63); (12%uint63, 41%uint63); (53%uint63, 27%uint63); (53%uint63, 28%uint63); (53%uint63, 29%uint63); (53%uint63, 30%uint63); (62%uint63, 55%uint63); (63%uint63, 56%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (13%uint63, 41%uint63); (53%uint63, 30%uint63); (14%uint63, 41%uint63); (15%uint63, 41%uint63); (37%uint63, 35%uint63); (15%uint63, 41%uint63); (18%uint63, 46%uint63); (42%uint63, 35%uint63); (43%uint63, 35%uint63); (44%uint63, 35%uint63); (45%uint63, 35%uint63); (18%uint63, 49%uint63); (18%uint63, 50%uint63); (18%uint63, 51%uint63); (18%uint63, 52%uint63); (17%uint63, 39%uint63); (59%uint63, 31%uint63); (16%uint63, 6%uint63); (23%uint63, 39%uint63); (24%uint63, 39%uint63); (25%uint63, 39%uint63); (26%uint63, 39%uint63); (16%uint63, 6%uint63); (61%uint63, 35%uint63); (61%uint63, 35%uint63); (61%uint63, 35%uint63); (61%uint63, 35%uint63); (32%uint63, 39%uint63); (16%uint63, 6%uint63); (32%uint63, 39%uint63); (18%uint63, 58%uint63); (59%uint63, 31%uint63); (59%uint63, 31%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 21%uint63); (2%uint63, 5%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 11%uint63); (9%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (10%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (52%uint63, 22%uint63); (53%uint63, 23%uint63); (55%uint63, 24%uint63); (57%uint63, 25%uint63); (59%uint63, 26%uint63); (61%uint63, 27%uint63); (61%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 29%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 38%uint63); (44%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 46%uint63); (2%uint63, 32%uint63); (2%uint63, 47%uint63); (2%uint63, 33%uint63); (2%uint63, 48%uint63); (2%uint63, 34%uint63); (2%uint63, 49%uint63); (2%uint63, 35%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (21%uint63, 5%uint63); (25%uint63, 11%uint63); (22%uint63, 8%uint63); (26%uint63, 18%uint63); (27%uint63, 19%uint63); (36%uint63, 10%uint63); (14%uint63, 31%uint63); (37%uint63, 17%uint63); (6%uint63, 9%uint63); (15%uint63, 58%uint63); (16%uint63, 59%uint63); (27%uint63, 38%uint63); (27%uint63, 39%uint63); (27%uint63, 40%uint63); (37%uint63, 20%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (37%uint63, 30%uint63); (47%uint63, 52%uint63); (48%uint63, 54%uint63); (28%uint63, 59%uint63); (29%uint63, 59%uint63); (25%uint63, 55%uint63); (25%uint63, 56%uint63); (25%uint63, 57%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (37%uint63, 41%uint63); (21%uint63, 32%uint63); (22%uint63, 60%uint63); (42%uint63, 59%uint63); (43%uint63, 59%uint63); (44%uint63, 59%uint63); (48%uint63, 54%uint63); (48%uint63, 54%uint63); (6%uint63, 33%uint63); (6%uint63, 34%uint63); (6%uint63, 35%uint63); (37%uint63, 41%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (22%uint63, 60%uint63); (22%uint63, 60%uint63); (25%uint63, 57%uint63); (25%uint63, 57%uint63); (51%uint63, 59%uint63); (53%uint63, 59%uint63); (27%uint63, 40%uint63); (6%uint63, 23%uint63); (27%uint63, 40%uint63); (6%uint63, 24%uint63); (6%uint63, 9%uint63); (6%uint63, 9%uint63); (6%uint63, 9%uint63); (21%uint63, 45%uint63); (21%uint63, 46%uint63); (36%uint63, 63%uint63); (44%uint63, 59%uint63); (44%uint63, 59%uint63); (37%uint63, 17%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (11%uint63, 5%uint63); (45%uint63, 13%uint63); (12%uint63, 8%uint63); (46%uint63, 17%uint63); (47%uint63, 18%uint63); (24%uint63, 9%uint63); (25%uint63, 16%uint63); (20%uint63, 31%uint63); (47%uint63, 35%uint63); (47%uint63, 36%uint63); (6%uint63, 10%uint63); (21%uint63, 48%uint63); (22%uint63, 49%uint63); (43%uint63, 19%uint63); (6%uint63, 14%uint63); (6%uint63, 15%uint63); (44%uint63, 30%uint63); (47%uint63, 52%uint63); (47%uint63, 53%uint63); (47%uint63, 54%uint63); (32%uint63, 8%uint63); (47%uint63, 36%uint63); (47%uint63, 36%uint63); (38%uint63, 49%uint63); (39%uint63, 49%uint63); (33%uint63, 8%uint63); (34%uint63, 8%uint63); (44%uint63, 37%uint63); (11%uint63, 23%uint63); (47%uint63, 36%uint63); (47%uint63, 36%uint63); (47%uint63, 36%uint63); (6%uint63, 26%uint63); (6%uint63, 27%uint63); (44%uint63, 37%uint63); (47%uint63, 54%uint63); (47%uint63, 54%uint63); (60%uint63, 49%uint63); (61%uint63, 49%uint63); (62%uint63, 49%uint63); (47%uint63, 36%uint63); (47%uint63, 36%uint63); (45%uint63, 13%uint63); (45%uint63, 13%uint63); (45%uint63, 13%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (39%uint63, 49%uint63); (39%uint63, 49%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (6%uint63, 42%uint63); (58%uint63, 8%uint63); (59%uint63, 8%uint63); (25%uint63, 16%uint63); (47%uint63, 36%uint63); (47%uint63, 36%uint63); (47%uint63, 54%uint63); (47%uint63, 54%uint63); (47%uint63, 54%uint63); (62%uint63, 49%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (59%uint63, 31%uint63); (61%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (53%uint63, 30%uint63); (55%uint63, 30%uint63); (55%uint63, 30%uint63); (12%uint63, 11%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (48%uint63, 3%uint63); (12%uint63, 43%uint63); (48%uint63, 3%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (49%uint63, 3%uint63); (12%uint63, 46%uint63); (50%uint63, 3%uint63); (12%uint63, 47%uint63); (51%uint63, 3%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_028_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_1RE0RC_0RF0RA_1LG0LE_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LD_---1LD_1LE0LC_0LF0LA_1RG0RE_1RA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1RD_0RC---_0RF1LG_1RC0RG_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1LD_0LC---_0LF1RG_1LC0LG_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD0LC_1LA0RB_1RD1RF_0RC---_0LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RD0RC_1RA0LB_1LD1LF_0LC---_0RA1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LG1RD_0RE---_0RF0LA_1RC0RG_1RB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RG1LD_0LE---_0LF0RA_1LC0LG_1LB1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_---0RD_1LE0RG_1LA0LD_0RC1LC_1LD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LF_---0LD_1RE0LG_1RA0RD_0LC1RC_1RD1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD0RD_1LE0LB_1LC0LD_0RG---_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LD0LD_1RE0RB_1RC0RD_0LG---_0LB1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RA_1RE1LC_1RF0RD_0LA1RD_0LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LA_1LE1RC_1LF0LD_0RA1LD_0RC1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1RE0RA_1RF0RA_1LC0RA_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1LE0LA_1LF0LA_1RC0LA_0RC0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1RE0RA_1RF0RA_1LC0RA_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1LE0LA_1LF0LA_1RC0LA_0RC0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_09 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1RE1RC_1RF1LE_1LC0RA_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1LE1LC_1LF1RE_1RC0LA_0RE1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_10 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1LF_1LE0RF_0LA0RC_1RA0LB_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0LD1RF_1RE0LF_0RA0LC_1LA0RB_0RE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1LF_1LE0RF_0LA0RC_1RA0RD_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_0LD1RF_1RE0LF_0RA0LC_1LA0LD_0RE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0RC_0LA1LE_0RE1RA_1LF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0LC_0RA1RE_0LE1LA_1RF1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1RE0RC_0LA1LE_0RE1RA_1LF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1LE0LC_0RA1RE_0LE1LA_1RF1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_1LE0RA_0LF1LF_0LA0RF_0LD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_1RE0LA_0RF1RF_0RA0LF_0RD1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_15 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_1LE0RA_1RG1LF_0LA0RF_0LD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_1RE0LA_1LG1RF_0RA0LF_0RD1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_16 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_17 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1LE0RB_0LA0LD_0RE0LE_0LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1RE0LB_0RA0RD_0LE0RE_0RD1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_18 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LD0LA_1RF0RB_1RD0LD_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_1RD0RA_1LF0LB_1LD0RD_0RA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_19 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_1RE0LA_1RF0RD_1LG0RE_0LB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_1LE0RA_1LF0LD_1RG0LE_0RB0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_20 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD---_1RE0LC_1RF0RD_1LA1LG_0RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD---_1LE0RC_1LF0LD_1RA1RG_0LE0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_21 : ~halts (TM_from_str "1RB0LG_0RC0LC_0LD0LG_1RE1LA_0RF---_1RG0RB_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0RC_0RD0RG_1LE1RA_0LF---_1LG0LB_1RC0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_22 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0RG_1LE0LD_1RC1RF_---1LD_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD0LG_1RE0RD_1LC1LF_---1RD_1LA0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_23 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LA_1LE1RF_1LB1LE_0RG1RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RA_1RE1LF_1RB1RE_0LG1LA_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RG_1LE0RE_0LF---_1LA0LB_0LF0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LG_1RE0LE_0RF---_1RA0RB_0RF0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_25 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RA_1RE0LF_1LD1RA_1LD0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD0LA_1LE0RF_1RD1LA_1RD0RC_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_26 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0LF_1LD0LE_1RB---_1LA1LF_1LF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD0RF_1RD0RE_1LB---_1RA1RF_1RF0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_27 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD---_0LE1LF_1RF0LG_1RG0LD_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD---_0RE1RF_1LF0RG_1LG0RD_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_28 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD---_1LE0RA_0RF0LD_1LA1RF_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD---_1RE0LA_0LF0RD_1RA1LF_0RB0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_29 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RA_0LE1LG_1RF0LC_0RA---_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD0LA_0RE1RG_1LF0RC_0LA---_0LE0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_30 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD---_0RE1RF_1LC1RG_1LA0LA_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD---_0LE1LF_1RC1LG_1RA0RA_1LD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_31 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0RC_0RE0RB_1LF0LF_0LG---_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0LC_0LE0LB_1RF0RF_0RG---_0RA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_32 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD---_0RE1RD_0RF0LC_1LF0RG_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD---_0LE1LD_0LF0RC_1RF0LG_0RA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_33 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD---_0RE1RD_0RF0RE_1LF0RG_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD---_0LE1LD_0LF0LE_1RF0LG_0RA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_34 : ~halts (TM_from_str "1RB0LG_0RC1LD_0RD---_0RE0RG_1LE0LF_0LA1RC_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1RD_0LD---_0LE0LG_1RE0RF_0RA1LC_0RF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_35 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD1RF_1LE0RF_0LA1LD_---1RA_0LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD1LF_1RE0LF_0RA1RD_---1LA_0RB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_36 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD1RF_1LE0RF_0LA1LD_---1RA_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD1LF_1RE0LF_0RA1RD_---1LA_0RB1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_37 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_1RE0RD_1RF1LE_---0LB_1LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_1LE0LD_1LF1RE_---0RB_1RB1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_38 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_1RE0RD_1RF1LE_---1RB_1LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_1LE0LD_1LF1RE_---1LB_1RB1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_39 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RF_1LE0RB_0LA1LD_---0LB_0LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0LF_1RE0LB_0RA1RD_---0RB_0RB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_40 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RF_1LE0RB_0LA1LD_---0LB_1RD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0LF_1RE0LB_0RA1RD_---0RB_1LD1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_41 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_0RC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_0LC1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_42 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RA_0RE1LA_1LF---_0LA1LC_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LA_0LE1RA_1RF---_0RA1RC_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_43 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RB_1LE0RG_1LA0RF_---0LD_1RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LB_1RE0LG_1RA0LF_---0RD_1LE1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_44 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD0RF_1LE0LG_0LA1LD_---1RA_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD0LF_1RE0RG_0RA1RD_---1LA_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_028_45 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LC0LD_1RA0LF_0LG0RB_---1LE_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RC0RD_1LA0RF_0RG0LB_---1RE_1LD0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_46 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LC_0LE1RA_0RF1LC_1RD0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RC_0RE1LA_0LF1RC_1LD0LA_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_47 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RB_1LE1RD_---1LA_0RA1RD_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LB_1RE1LD_---1RA_0LA1LD_0RA0RF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_48 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LG_1RE0RA_0LB0RE_1LG---_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD0RG_1LE0LA_0RB0LE_1RG---_0RA1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_49 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LA_0RE---_0RB1RF_1RC0LC_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD0RA_0LE---_0LB1LF_1LC0RC_0RC0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_50 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LA_0RE---_0RB1RF_1RC0LC_1LE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD0RA_0LE---_0LB1LF_1LC0RC_1RE0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_51 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LA_1RE1RC_1RG0RF_0RD---_1LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD0RA_1LE1LC_1LG0LF_0LD---_1RA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_52 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RF1LD_0LE0RA_0LC0RE_0RA0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RB0LC_1LF1RD_0RE0LA_0RC0LE_0LA0LG_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_53 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0RD_0RE1RD_1RC0RA_1LG0RF_0LA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC---_1LF0LD_0LE1LD_1LC0LA_1RG0LF_0RA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_54 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_0RE1RD_1RF0RG_0RA---_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD1RB_0LE1LD_1LF0LG_0LA---_0RG1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_55 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_0RF1RE_0RA1RD_---0RG_1LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD1RB_0LF1LE_0LA1LD_---0LG_1RE1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_56 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_0RF1RE_0RA1RD_---0RG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD1RB_0LF1LE_0LA1LD_---0LG_1RE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_57 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RB0LC_1LA1RE_0RF---_1RA0RD_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RD_0LB0RC_1RA1LE_0LF---_1LA0LD_0RF1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_58 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA0LC_1LA1RE_0RF---_1RA0RD_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA0RC_1RA1LE_0LF---_1LA0LD_0RF1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_59 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LB_0RF0RB_1RF0LC_0RA1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LD0RB_0LF0LB_1LF0RC_0LA1LA_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_60 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RA0RC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LA0LC_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_61 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RA0RC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LA0LC_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_62 : ~halts (TM_from_str "1RB0LG_1LC0LG_---1RD_1RE0RD_1LF0RC_1LA1LE_0LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0RG_---1LD_1LE0LD_1RF0LC_1RA1RE_0RA1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_63 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LB_1RE1LB_1LA1RF_0RE1RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RB_1LE1RB_1RA1LF_0LE1LD_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_64 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF1LD_0RE0RG_---0LB_1RD0LB_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF1RD_0LE0LG_---0RB_1LD0RB_1RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_65 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1RB0LA_1LC1RF_1RA---_0LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1LB0RA_1RC1LF_1LA---_0RE0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_028_66 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_1RF1LE_1RB---_1RA0RG_0LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_1LF1RE_1LB---_1LA0LG_0RC0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_67 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LA_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_68 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LA_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_69 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_70 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA0RB_1RF0RG_---0RD_1LC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD0RB_1RA0LB_1LF0LG_---0LD_1RC1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_71 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB1LD_1LC1LA_---1RF_0RA1RF_0LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB1RD_1RC1RA_---1LF_0LA1LF_0RA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_72 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LD_1LA0LA_1RF---_0RA0LB_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LD0RD_1RA0RA_1LF---_0LA0RB_0RC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_73 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LB_1RE1LB_1RG1RF_---1RB_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RB_1LE1RB_1LG1LF_---1LB_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_74 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LD_1LA1LB_0RF1RD_---0RB_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RD_1RA1RB_0LF1LD_---0LB_0RA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_75 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LD_1LA1LB_0RF1RD_---0RB_0LA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RD_1RA1RB_0LF1LD_---0LB_0RA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_76 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_1LE0LB_1RF1RG_---0RA_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_1RE0RB_1LF1LG_---0LA_0LD0RC") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_77 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0RD_1LA1LB_0RF1RA_---0RE_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0LD_1RA1RB_0LF1LA_---0LE_1RA1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_78 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD0LB_0RF1LE_0RA0LC_0RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LD0RB_0LF1RE_0LA0RC_0LA0LG_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_028_79 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD1LD_0LE0LB_1RF1LD_0RA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD1RD_0RE0RB_1LF1RD_0LA1LG_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_80 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG0LD_1LE1RB_1LF0LB_1RB0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LG0RD_1RE1LB_1RF0RB_1LB0LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_81 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RF0RD_1RC0LE_0LC---_1LG1RD_0LC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LF0LD_1LC0RE_0RC---_1RG1LD_0RC0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_82 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RF0RD_1RC0LE_0LC---_1LG1RD_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LF0LD_1LC0RE_0RC---_1RG1LD_1LB0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_83 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RB0LB_0RC0LE_1RF1LA_1RG---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1RD_1LB0RB_0LC0RE_1LF1RA_1LG---_0LD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_84 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD0LB_0RA0RE_1RF1RG_0RC1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD0RB_0LA0LE_1LF1LG_0LC1LE_0LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_85 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD0LB_---1RA_0RF0RD_1LC0RG_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LD0RB_---1LA_0LF0LD_1RC0LG_0RA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_86 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD1LB_---1RE_1RC0RF_0RB1LG_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD1RB_---1LE_1LC0LF_0LB1RG_0LA0RF") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_028_87 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD1LB_---1RE_1RD0RF_0RB1LG_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD1RB_---1LE_1LD0LF_0LB1RG_0LA0RF") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_88 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RG0LD_1RE1LF_0RB0RD_0LD0LE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LG0RD_1LE1RF_0LB0LD_0RD0RE_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_89 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LB_1LE0RE_1RF0LD_---0RG_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RB_1RE0LE_1LF0RD_---0LG_1LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_90 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RF0LD_0RE0RC_1RC---_1LA0RA_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LD_1LF0RD_0LE0LC_1LC---_1RA0LA_0RF1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_91 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1LB_1LA0LD_1RA0RF_---0RA_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1RB_1RA0RD_1LA0LF_---0LA_0RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_028_92 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE0LD_1LC0RF_1RD1RA_0RG1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RE0RD_1RC0LF_1LD1LA_0LG1LA_---1LD") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_93 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_0RD1LA_1RC---_1RB0RC_1LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_0LD1RA_1LC---_1LB0LC_1RA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_94 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF1LD_1LA0LC_1RC0LE_0RA---_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF1RD_1RA0RC_1LC0RE_0LA---_0RA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_95 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF1LD_1LA1LB_---0LD_1RA0RC_1RG0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF1RD_1RA1RB_---0RD_1LA0LC_1LG0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_96 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD1LB_0RC0RE_---0RF_0RA0LG_1RF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD1RB_0LC0LE_---0LF_0LA0RG_1LF0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_028_97 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LB0RC_1RA0RD_---0RG_1LE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_1RB0LC_1LA0LD_---0LG_1RE0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_028_98 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RG1RD_0RG1LE_1LA0LE_0RA---_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LG1LD_0LG1RE_1RA0RE_0LA---_1RC0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_028_99 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD1LB_0LB0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_1RC1LG_1LD1RB_0RB0LE_---1LF_1LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
