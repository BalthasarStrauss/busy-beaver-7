(* FAR7_008.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 8/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (51%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (29%uint63, 24%uint63); (30%uint63, 25%uint63); (31%uint63, 35%uint63); (34%uint63, 36%uint63); (46%uint63, 48%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (52%uint63, 57%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (6%uint63, 28%uint63); (7%uint63, 9%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (51%uint63, 26%uint63); (51%uint63, 27%uint63); (53%uint63, 57%uint63); (54%uint63, 57%uint63); (7%uint63, 12%uint63); (5%uint63, 37%uint63); (5%uint63, 38%uint63); (5%uint63, 41%uint63); (55%uint63, 57%uint63); (56%uint63, 57%uint63); (5%uint63, 43%uint63); (51%uint63, 32%uint63); (51%uint63, 33%uint63); (6%uint63, 39%uint63); (6%uint63, 40%uint63); (7%uint63, 13%uint63); (7%uint63, 14%uint63); (6%uint63, 42%uint63); (7%uint63, 15%uint63); (6%uint63, 44%uint63); (7%uint63, 15%uint63); (56%uint63, 57%uint63); (5%uint63, 50%uint63); (5%uint63, 50%uint63); (51%uint63, 45%uint63); (51%uint63, 45%uint63); (6%uint63, 44%uint63); (5%uint63, 59%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (5%uint63, 62%uint63); (61%uint63, 58%uint63); (61%uint63, 60%uint63); (6%uint63, 28%uint63); (61%uint63, 63%uint63); (5%uint63, 62%uint63); (6%uint63, 28%uint63); (61%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (15%uint63, 2%uint63); (16%uint63, 3%uint63); (17%uint63, 4%uint63); (59%uint63, 5%uint63); (61%uint63, 51%uint63); (28%uint63, 25%uint63); (31%uint63, 27%uint63); (33%uint63, 29%uint63); (34%uint63, 30%uint63); (46%uint63, 45%uint63); (47%uint63, 48%uint63); (47%uint63, 48%uint63); (57%uint63, 14%uint63); (15%uint63, 21%uint63); (57%uint63, 18%uint63); (57%uint63, 19%uint63); (57%uint63, 20%uint63); (15%uint63, 22%uint63); (15%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 6%uint63); (16%uint63, 7%uint63); (16%uint63, 8%uint63); (16%uint63, 9%uint63); (59%uint63, 26%uint63); (61%uint63, 52%uint63); (59%uint63, 35%uint63); (57%uint63, 32%uint63); (59%uint63, 36%uint63); (59%uint63, 37%uint63); (57%uint63, 38%uint63); (15%uint63, 41%uint63); (57%uint63, 39%uint63); (57%uint63, 40%uint63); (61%uint63, 53%uint63); (61%uint63, 54%uint63); (61%uint63, 55%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (16%uint63, 10%uint63); (16%uint63, 11%uint63); (16%uint63, 12%uint63); (16%uint63, 12%uint63); (59%uint63, 50%uint63); (57%uint63, 49%uint63); (57%uint63, 49%uint63); (59%uint63, 50%uint63); (15%uint63, 44%uint63); (61%uint63, 55%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (61%uint63, 56%uint63); (61%uint63, 58%uint63); (57%uint63, 14%uint63); (61%uint63, 58%uint63); (57%uint63, 63%uint63); (34%uint63, 30%uint63); (57%uint63, 63%uint63); (34%uint63, 30%uint63); (15%uint63, 24%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (15%uint63, 2%uint63); (16%uint63, 3%uint63); (17%uint63, 4%uint63); (61%uint63, 5%uint63); (62%uint63, 51%uint63); (30%uint63, 25%uint63); (38%uint63, 27%uint63); (39%uint63, 28%uint63); (40%uint63, 29%uint63); (49%uint63, 45%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (58%uint63, 14%uint63); (15%uint63, 19%uint63); (58%uint63, 18%uint63); (58%uint63, 20%uint63); (58%uint63, 21%uint63); (15%uint63, 22%uint63); (16%uint63, 6%uint63); (15%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 7%uint63); (16%uint63, 8%uint63); (16%uint63, 9%uint63); (61%uint63, 26%uint63); (62%uint63, 52%uint63); (61%uint63, 32%uint63); (61%uint63, 33%uint63); (61%uint63, 34%uint63); (58%uint63, 31%uint63); (15%uint63, 41%uint63); (62%uint63, 53%uint63); (62%uint63, 54%uint63); (62%uint63, 55%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (58%uint63, 35%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (16%uint63, 10%uint63); (16%uint63, 11%uint63); (16%uint63, 12%uint63); (16%uint63, 12%uint63); (61%uint63, 48%uint63); (61%uint63, 48%uint63); (15%uint63, 44%uint63); (62%uint63, 55%uint63); (58%uint63, 47%uint63); (58%uint63, 47%uint63); (62%uint63, 56%uint63); (62%uint63, 56%uint63); (62%uint63, 56%uint63); (62%uint63, 56%uint63); (62%uint63, 56%uint63); (62%uint63, 57%uint63); (62%uint63, 57%uint63); (58%uint63, 14%uint63); (40%uint63, 29%uint63); (40%uint63, 29%uint63); (58%uint63, 63%uint63); (58%uint63, 63%uint63); (15%uint63, 24%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (9%uint63, 5%uint63); (21%uint63, 8%uint63); (14%uint63, 10%uint63); (51%uint63, 11%uint63); (54%uint63, 12%uint63); (6%uint63, 13%uint63); (60%uint63, 16%uint63); (20%uint63, 15%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (29%uint63, 17%uint63); (60%uint63, 22%uint63); (28%uint63, 27%uint63); (6%uint63, 26%uint63); (39%uint63, 23%uint63); (29%uint63, 24%uint63); (29%uint63, 25%uint63); (60%uint63, 34%uint63); (36%uint63, 30%uint63); (6%uint63, 45%uint63); (48%uint63, 32%uint63); (40%uint63, 37%uint63); (41%uint63, 38%uint63); (29%uint63, 35%uint63); (52%uint63, 31%uint63); (60%uint63, 46%uint63); (54%uint63, 42%uint63); (6%uint63, 33%uint63); (58%uint63, 53%uint63); (20%uint63, 47%uint63); (50%uint63, 17%uint63); (6%uint63, 45%uint63); (41%uint63, 49%uint63); (36%uint63, 30%uint63); (48%uint63, 43%uint63); (48%uint63, 44%uint63); (60%uint63, 16%uint63); (60%uint63, 16%uint63); (60%uint63, 16%uint63); (6%uint63, 19%uint63); (20%uint63, 47%uint63); (20%uint63, 47%uint63); (29%uint63, 59%uint63); (6%uint63, 45%uint63); (28%uint63, 27%uint63); (60%uint63, 61%uint63); (48%uint63, 63%uint63); (54%uint63, 62%uint63); (36%uint63, 30%uint63); (60%uint63, 46%uint63); (58%uint63, 53%uint63); (36%uint63, 30%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (60%uint63, 46%uint63); (41%uint63, 49%uint63); (36%uint63, 30%uint63); (6%uint63, 45%uint63); (6%uint63, 19%uint63); (20%uint63, 47%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (12%uint63, 4%uint63); (18%uint63, 6%uint63); (52%uint63, 9%uint63); (25%uint63, 10%uint63); (53%uint63, 13%uint63); (57%uint63, 14%uint63); (7%uint63, 11%uint63); (30%uint63, 15%uint63); (35%uint63, 23%uint63); (57%uint63, 19%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (49%uint63, 20%uint63); (43%uint63, 27%uint63); (45%uint63, 28%uint63); (57%uint63, 22%uint63); (7%uint63, 21%uint63); (49%uint63, 29%uint63); (56%uint63, 36%uint63); (7%uint63, 26%uint63); (12%uint63, 24%uint63); (58%uint63, 34%uint63); (57%uint63, 31%uint63); (56%uint63, 41%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63); (49%uint63, 42%uint63); (57%uint63, 39%uint63); (7%uint63, 37%uint63); (58%uint63, 46%uint63); (58%uint63, 47%uint63); (25%uint63, 38%uint63); (57%uint63, 14%uint63); (12%uint63, 40%uint63); (56%uint63, 41%uint63); (30%uint63, 15%uint63); (7%uint63, 44%uint63); (58%uint63, 61%uint63); (12%uint63, 48%uint63); (49%uint63, 42%uint63); (57%uint63, 14%uint63); (56%uint63, 41%uint63); (57%uint63, 14%uint63); (25%uint63, 50%uint63); (25%uint63, 51%uint63); (58%uint63, 61%uint63); (57%uint63, 39%uint63); (30%uint63, 15%uint63); (30%uint63, 15%uint63); (52%uint63, 54%uint63); (52%uint63, 55%uint63); (7%uint63, 62%uint63); (7%uint63, 63%uint63); (57%uint63, 14%uint63); (52%uint63, 59%uint63); (57%uint63, 22%uint63); (7%uint63, 63%uint63); (7%uint63, 63%uint63); (25%uint63, 51%uint63); (35%uint63, 23%uint63); (35%uint63, 23%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (13%uint63, 4%uint63); (18%uint63, 5%uint63); (25%uint63, 10%uint63); (6%uint63, 9%uint63); (6%uint63, 12%uint63); (6%uint63, 14%uint63); (7%uint63, 11%uint63); (29%uint63, 15%uint63); (43%uint63, 23%uint63); (7%uint63, 16%uint63); (6%uint63, 19%uint63); (7%uint63, 17%uint63); (46%uint63, 21%uint63); (60%uint63, 30%uint63); (62%uint63, 31%uint63); (6%uint63, 20%uint63); (7%uint63, 22%uint63); (7%uint63, 26%uint63); (46%uint63, 27%uint63); (62%uint63, 37%uint63); (63%uint63, 24%uint63); (52%uint63, 34%uint63); (6%uint63, 28%uint63); (62%uint63, 42%uint63); (46%uint63, 39%uint63); (7%uint63, 35%uint63); (6%uint63, 36%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (52%uint63, 44%uint63); (52%uint63, 45%uint63); (25%uint63, 38%uint63); (62%uint63, 42%uint63); (7%uint63, 40%uint63); (63%uint63, 41%uint63); (29%uint63, 50%uint63); (46%uint63, 39%uint63); (62%uint63, 42%uint63); (52%uint63, 61%uint63); (63%uint63, 47%uint63); (6%uint63, 56%uint63); (25%uint63, 53%uint63); (25%uint63, 54%uint63); (6%uint63, 51%uint63); (52%uint63, 61%uint63); (7%uint63, 58%uint63); (7%uint63, 59%uint63); (46%uint63, 21%uint63); (7%uint63, 40%uint63); (6%uint63, 20%uint63); (29%uint63, 50%uint63); (29%uint63, 50%uint63); (7%uint63, 59%uint63); (7%uint63, 17%uint63); (7%uint63, 59%uint63); (43%uint63, 23%uint63); (43%uint63, 23%uint63); (6%uint63, 56%uint63); (25%uint63, 54%uint63); (6%uint63, 56%uint63); (6%uint63, 19%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (8%uint63, 3%uint63); (14%uint63, 4%uint63); (18%uint63, 6%uint63); (60%uint63, 9%uint63); (26%uint63, 10%uint63); (61%uint63, 12%uint63); (63%uint63, 13%uint63); (7%uint63, 11%uint63); (32%uint63, 15%uint63); (37%uint63, 23%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (63%uint63, 19%uint63); (50%uint63, 21%uint63); (47%uint63, 27%uint63); (48%uint63, 28%uint63); (63%uint63, 22%uint63); (7%uint63, 20%uint63); (48%uint63, 36%uint63); (50%uint63, 30%uint63); (7%uint63, 25%uint63); (14%uint63, 24%uint63); (59%uint63, 31%uint63); (48%uint63, 40%uint63); (63%uint63, 29%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (7%uint63, 35%uint63); (50%uint63, 45%uint63); (26%uint63, 38%uint63); (63%uint63, 39%uint63); (59%uint63, 43%uint63); (59%uint63, 44%uint63); (48%uint63, 40%uint63); (14%uint63, 41%uint63); (63%uint63, 57%uint63); (32%uint63, 15%uint63); (7%uint63, 42%uint63); (14%uint63, 46%uint63); (59%uint63, 44%uint63); (48%uint63, 40%uint63); (26%uint63, 49%uint63); (26%uint63, 51%uint63); (50%uint63, 45%uint63); (59%uint63, 44%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (32%uint63, 15%uint63); (63%uint63, 39%uint63); (32%uint63, 15%uint63); (37%uint63, 23%uint63); (37%uint63, 23%uint63); (7%uint63, 52%uint63); (7%uint63, 53%uint63); (37%uint63, 23%uint63); (7%uint63, 17%uint63); (37%uint63, 23%uint63); (63%uint63, 22%uint63); (60%uint63, 54%uint63); (60%uint63, 55%uint63); (7%uint63, 56%uint63); (60%uint63, 62%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (7%uint63, 22%uint63); (8%uint63, 24%uint63); (18%uint63, 15%uint63); (2%uint63, 9%uint63); (2%uint63, 10%uint63); (53%uint63, 34%uint63); (54%uint63, 35%uint63); (55%uint63, 36%uint63); (56%uint63, 40%uint63); (57%uint63, 48%uint63); (58%uint63, 49%uint63); (20%uint63, 59%uint63); (58%uint63, 49%uint63); (25%uint63, 63%uint63); (2%uint63, 17%uint63); (28%uint63, 59%uint63); (2%uint63, 21%uint63); (30%uint63, 63%uint63); (18%uint63, 19%uint63); (29%uint63, 59%uint63); (18%uint63, 23%uint63); (2%uint63, 11%uint63); (37%uint63, 63%uint63); (38%uint63, 63%uint63); (2%uint63, 26%uint63); (2%uint63, 27%uint63); (2%uint63, 12%uint63); (41%uint63, 59%uint63); (42%uint63, 59%uint63); (43%uint63, 59%uint63); (18%uint63, 31%uint63); (18%uint63, 32%uint63); (18%uint63, 33%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (52%uint63, 59%uint63); (18%uint63, 39%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (52%uint63, 59%uint63); (50%uint63, 63%uint63); (51%uint63, 63%uint63); (51%uint63, 63%uint63); (18%uint63, 44%uint63); (18%uint63, 44%uint63); (2%uint63, 16%uint63); (2%uint63, 16%uint63); (2%uint63, 47%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (2%uint63, 10%uint63); (20%uint63, 60%uint63); (20%uint63, 61%uint63); (20%uint63, 61%uint63); (38%uint63, 63%uint63); (18%uint63, 23%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (42%uint63, 26%uint63); (44%uint63, 27%uint63); (46%uint63, 28%uint63); (47%uint63, 29%uint63); (47%uint63, 29%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 54%uint63); (2%uint63, 60%uint63); (2%uint63, 54%uint63); (2%uint63, 61%uint63); (2%uint63, 61%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (19%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (41%uint63, 3%uint63); (9%uint63, 22%uint63); (42%uint63, 5%uint63); (12%uint63, 23%uint63); (13%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (42%uint63, 6%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (42%uint63, 7%uint63); (42%uint63, 8%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (42%uint63, 10%uint63); (42%uint63, 11%uint63); (42%uint63, 14%uint63); (42%uint63, 15%uint63); (42%uint63, 15%uint63); (30%uint63, 60%uint63); (31%uint63, 60%uint63); (32%uint63, 60%uint63); (33%uint63, 60%uint63); (34%uint63, 60%uint63); (35%uint63, 60%uint63); (36%uint63, 60%uint63); (37%uint63, 60%uint63); (37%uint63, 60%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (58%uint63, 5%uint63); (48%uint63, 22%uint63); (49%uint63, 22%uint63); (42%uint63, 15%uint63); (41%uint63, 38%uint63); (41%uint63, 39%uint63); (54%uint63, 24%uint63); (55%uint63, 24%uint63); (62%uint63, 22%uint63); (50%uint63, 26%uint63); (51%uint63, 26%uint63); (42%uint63, 43%uint63); (42%uint63, 44%uint63); (42%uint63, 52%uint63); (42%uint63, 53%uint63); (40%uint63, 28%uint63); (40%uint63, 28%uint63); (42%uint63, 46%uint63); (42%uint63, 47%uint63); (42%uint63, 53%uint63); (55%uint63, 24%uint63); (41%uint63, 45%uint63); (56%uint63, 26%uint63); (30%uint63, 60%uint63); (62%uint63, 22%uint63); (42%uint63, 57%uint63); (62%uint63, 22%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (16%uint63, 2%uint63); (17%uint63, 3%uint63); (17%uint63, 4%uint63); (17%uint63, 5%uint63); (17%uint63, 6%uint63); (17%uint63, 7%uint63); (17%uint63, 8%uint63); (17%uint63, 9%uint63); (17%uint63, 10%uint63); (17%uint63, 10%uint63); (23%uint63, 24%uint63); (27%uint63, 29%uint63); (13%uint63, 18%uint63); (28%uint63, 32%uint63); (31%uint63, 42%uint63); (13%uint63, 22%uint63); (13%uint63, 25%uint63); (16%uint63, 11%uint63); (39%uint63, 49%uint63); (40%uint63, 50%uint63); (45%uint63, 55%uint63); (16%uint63, 12%uint63); (13%uint63, 30%uint63); (17%uint63, 34%uint63); (16%uint63, 14%uint63); (45%uint63, 55%uint63); (13%uint63, 36%uint63); (13%uint63, 38%uint63); (17%uint63, 44%uint63); (16%uint63, 15%uint63); (13%uint63, 43%uint63); (17%uint63, 48%uint63); (17%uint63, 35%uint63); (17%uint63, 33%uint63); (17%uint63, 41%uint63); (16%uint63, 19%uint63); (17%uint63, 47%uint63); (16%uint63, 20%uint63); (13%uint63, 54%uint63); (13%uint63, 56%uint63); (17%uint63, 57%uint63); (17%uint63, 59%uint63); (16%uint63, 21%uint63); (17%uint63, 37%uint63); (13%uint63, 56%uint63); (17%uint63, 51%uint63); (17%uint63, 52%uint63); (17%uint63, 46%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 53%uint63); (17%uint63, 61%uint63); (17%uint63, 61%uint63); (16%uint63, 26%uint63); (17%uint63, 63%uint63); (16%uint63, 26%uint63); (17%uint63, 9%uint63); (17%uint63, 60%uint63); (17%uint63, 58%uint63); (17%uint63, 53%uint63); (17%uint63, 9%uint63); (17%uint63, 60%uint63); (17%uint63, 62%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (7%uint63, 4%uint63); (24%uint63, 6%uint63); (9%uint63, 8%uint63); (32%uint63, 11%uint63); (33%uint63, 16%uint63); (41%uint63, 14%uint63); (12%uint63, 10%uint63); (43%uint63, 17%uint63); (15%uint63, 13%uint63); (54%uint63, 25%uint63); (44%uint63, 18%uint63); (21%uint63, 19%uint63); (54%uint63, 31%uint63); (52%uint63, 20%uint63); (7%uint63, 22%uint63); (54%uint63, 38%uint63); (54%uint63, 40%uint63); (27%uint63, 23%uint63); (54%uint63, 46%uint63); (52%uint63, 28%uint63); (45%uint63, 58%uint63); (34%uint63, 29%uint63); (24%uint63, 30%uint63); (7%uint63, 26%uint63); (50%uint63, 61%uint63); (52%uint63, 37%uint63); (54%uint63, 62%uint63); (48%uint63, 36%uint63); (33%uint63, 56%uint63); (7%uint63, 35%uint63); (24%uint63, 51%uint63); (32%uint63, 63%uint63); (52%uint63, 49%uint63); (50%uint63, 61%uint63); (48%uint63, 36%uint63); (54%uint63, 62%uint63); (7%uint63, 39%uint63); (50%uint63, 61%uint63); (7%uint63, 42%uint63); (24%uint63, 53%uint63); (50%uint63, 61%uint63); (24%uint63, 55%uint63); (24%uint63, 57%uint63); (43%uint63, 17%uint63); (7%uint63, 47%uint63); (50%uint63, 61%uint63); (52%uint63, 49%uint63); (54%uint63, 62%uint63); (43%uint63, 17%uint63); (33%uint63, 56%uint63); (24%uint63, 59%uint63); (33%uint63, 56%uint63); (32%uint63, 63%uint63); (33%uint63, 56%uint63); (7%uint63, 22%uint63); (33%uint63, 56%uint63); (12%uint63, 10%uint63); (33%uint63, 56%uint63); (21%uint63, 19%uint63); (12%uint63, 10%uint63); (7%uint63, 47%uint63); (54%uint63, 25%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_008_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LE0LD_1LA1LB_1LD0RF_1RG1RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_0RE0RD_1RA1RB_1RD0LF_1LG1LA_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RE0LD_1LB1LF_0RG1LF_1LA0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LE0RD_1RB1RF_0LG1RF_1RA0LB_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_1LB1LF_0RG1LF_1LA0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0RD_1RB1RF_0LG1RF_1RA0LB_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LE0LD_1LA0RE_1RF1RD_---0RG_1LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RE0RD_1RA0LE_1LF1LD_---0LG_1RC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_04 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RD0LD_1LB1LE_1LA0RB_0RG1LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LF_0LD0RD_1RB1RE_1RA0LB_0LG1RE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_05 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD0LC_1RE---_0RF0RC_1LF1LA_1RF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD0RC_1LE---_0LF0LC_1RF1RA_1LF1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_06 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_07 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RF1LD_0LE0RD_0RB1LF_1LA1RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LG_1LF1RD_0RE0LD_0LB1RF_1RA1LC_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_08 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RF1LD_0LE1RE_1RC1LF_1LA0RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1RC1LG_1LF1RD_0RE1LE_1LC1RF_1RA0LD_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_09 : ~halts (TM_from_str "1RB0LA_1RC0LB_0RD0RG_1LE1RD_1LA1LF_0RF0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0RB_0LD0LG_1RE1LD_1RA1RF_0LF0LB_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_10 : ~halts (TM_from_str "1RB0LA_1RC0LB_0RD1RF_0RE0RG_1LE1LA_---1RG_0RC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0RB_0LD1LF_0LE0LG_1RE1RA_---1LG_0LC1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_11 : ~halts (TM_from_str "1RB0LA_1RC0LB_1RD0RG_1LE0RD_1RF1LA_1LE1RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0RB_1LD0LG_1RE0LD_1LF1RA_1RE1LF_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_12 : ~halts (TM_from_str "1RB0LA_1RC0LC_0LD1RG_---1LE_0LF0RF_1LA0RB_1RF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0RC_0RD1LG_---1RE_0RF0LF_1RA0LB_1LF1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_13 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD---_1RE1LG_1LF0RE_1LA1RF_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD---_1LE1RG_1RF0LE_1RA1LF_1RD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_14 : ~halts (TM_from_str "1RB0LA_1RC0RA_0LD1RF_1LA1LE_0RF0LB_1RD0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LA_0RD1LF_1RA1RE_0LF0RB_1LD0LG_0RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_15 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RG_1LE1LA_0LA0LF_0LD0RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LG_1RE1RA_0RA0RF_0RD0LF_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RG_1LE1LA_1RD0LF_0LD0RF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LG_1RE1RA_1LD0RF_0RD0LF_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_17 : ~halts (TM_from_str "1RB0LA_1RC0RB_0RD0RA_1LE1RD_0LF0RE_0LG0LD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LB_0LD0LA_1RE1LD_0RF0LE_0RG0RD_1RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_18 : ~halts (TM_from_str "1RB0LA_1RC0RB_1LD1RF_---0LE_0LC1LA_1RB0LG_1LB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LB_1RD1LF_---0RE_0RC1RA_1LB0RG_1RB1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_19 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0LC_1RF1LE_1LG0LC_---0RA_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0RC_1LF1RE_1RG0RC_---0LA_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_20 : ~halts (TM_from_str "1RB0LA_1RC0RE_0LD0RG_0LE1LD_1RF1LA_0RB1RA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LE_0RD0LG_0RE1RD_1LF1RA_0LB1LA_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_21 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1RE_---1LA_0RG0RF_1RA1RC_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1LE_---1RA_0LG0LF_1LA1LC_0LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_22 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RA_0LF0LE_0LD0LC_1RA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LA_0RF0RE_0RD0RC_1LA0LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_23 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RC_1RG1LE_1RA0LE_---1RE_1LD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LC_1LG1RE_1LA0RE_---1LE_1RD1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_0LD1RG_0LE1LE_---0LF_1LA0RA_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LG_0RD1LG_0RE1RE_---0RF_1RA0LA_1LF0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_25 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0RC_1RE1RA_1LF1RD_1LA1LF_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD0LC_1LE1LA_1RF1LD_1RA1RF_---0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_26 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RB_---0RE_1RG1LF_0LE0LA_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LB_---0LE_1LG1RF_0RE0RA_1LB0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_27 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RC_0LE1LA_1LF0RE_1LD0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LC_0RE1RA_1RF0LE_1RD0LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_28 : ~halts (TM_from_str "1RB0LA_1RC1LD_1RD0RF_0LB1LE_1RC1LA_---1RG_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1RD_1LD0LF_0RB1RE_1LC1RA_---1LG_1LA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_29 : ~halts (TM_from_str "1RB0LA_1RC1LD_1RD0RF_0LB1LE_1RF1LA_---1RG_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1RD_1LD0LF_0RB1RE_1LF1RA_---1LG_1LA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_30 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD1RD_---0LE_1RG1LF_1LB1LE_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD1LD_---0RE_1LG1RF_1RB1RE_1LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_31 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD1LD_1RE1LA_1RF0RC_1LD0RG_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD1RD_1LE1RA_1LF0LC_1RD0LG_---0LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_32 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD1LD_1RE1LA_1RF0RC_1LD0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD1RD_1LE1RA_1LF0LC_1RD0LG_---1LB") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_33 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD1LD_1RE1LA_1RF0RC_1LD1RG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD1RD_1LE1RA_1LF0LC_1RD1LG_---0RE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_34 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0RE_1LF0LC_1LC1RG_0RA0RB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0LE_1RF0RC_1RC1LG_0LA0LB_---0LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_35 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1RG_1LF0RE_0RC---_1LG1LA_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LD_0RD1LG_1RF0LE_0LC---_1RG1RA_0RD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_36 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD---_1RE1LG_1LF0RE_1LA1RF_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD---_1LE1RG_1RF0LE_1RA1LF_1RD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_37 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RF_1LA1LD_---0RA_1RA0RG_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LF_1RA1RD_---0LA_1LA0LG_0LF0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_38 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RF_1LA1LD_1LG0RA_1RA0RE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LF_1RA1RD_1RG0LA_1LA0LE_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_39 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1LE_1LA0RB_1LF0LG_---0LE_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1RE_1RA0LB_1RF0RG_---0RE_0RA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_40 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0LD_0LE0RB_1LC1LD_1LC0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0RD_0RE0LB_1RC1RD_1RC0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_41 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RA_0LE0RG_1LF1LE_1RA0RC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LA_0RE0LG_1RF1RE_1LA0LC_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_42 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RA_0LE1RG_1LF1LE_1RA0RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LA_0RE1LG_1RF1RE_1LA0LC_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_43 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RA_0LE1RG_1LF1LE_1RA0RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LA_0RE1LG_1RF1RE_1LA0LC_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_44 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_1RC0LE_1LA1LF_0LD0RB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_1LC0RE_1RA1RF_0RD0LB_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_45 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1LC0RD_0RF0RA_1RC1RG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1RC0LD_0LF0LA_1LC1LG_1LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_46 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1LC0RD_0RF0RA_1RC1RG_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1RC0LD_0LF0LA_1LC1LG_1LD0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_47 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1RC_1RE0RD_0RF---_1RG1LA_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1LC_1LE0LD_0LF---_1LG1RA_0LA1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_48 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1RC_1RE0RD_0RF---_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1LC_1LE0LD_0LF---_1LG1LE_0LA1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_49 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RE1RD_1LA0RC_0RF---_1RG1LA_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0RD_1LE1LD_1RA0LC_0LF---_1LG1RA_0LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_50 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RE1RD_1LA0RC_0RF---_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0RD_1LE1LD_1RA0LC_0LF---_1LG1LE_0LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_51 : ~halts (TM_from_str "1RB0LB_0LC0LE_1RE1RD_1LA---_0RF0RC_1RG1RE_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0RE_1LE1LD_1RA---_0LF0LC_1LG1LE_0LA1LF") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_52 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LD1LC_1LE0RF_1RD0LA_---1RG_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RD1RC_1RE0LF_1LD0RA_---1LG_0LG1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_53 : ~halts (TM_from_str "1RB0LB_0LC0RC_1RD1LA_1LE0RF_1RB0LA_1RB0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LC_1LD1RA_1RE0LF_1LB0RA_1LB0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_54 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1LC_1RE0RG_1LF0RF_0LA1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RD1RC_1LE0LG_1RF0LF_0RA1LA_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_55 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RC1LD_0LE0LA_1LF0RG_0RF1RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LC1RD_0RE0RA_1RF0LG_0LF1LA_1RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_56 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RC1LD_0LE0LA_1LF1RG_0RF1RA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LC1RD_0RE0RA_1RF1LG_0LF1LA_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_57 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RD0LD_1LC1LE_1LA0LE_1RA0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LD0RD_1RC1RE_1RA0RE_1LA0LG_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_58 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LD1LD_1RD0LE_1LA1RF_1RB0LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC0LG_0RD1RD_1LD0RE_1RA1LF_1LB0RD_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_59 : ~halts (TM_from_str "1RB0LB_0LC1LA_1LG0LD_1RE0RD_1RF---_1RC0RG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RA_1RG0RD_1LE0LD_1LF---_1LC0LG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_60 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE0LD_1LB0LG_0RF---_0RA1RF_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE0RD_1RB0RG_0LF---_0LA1LF_1LG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_61 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_0LG0RE_1RG1RF_0RE---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_0RG0LE_1LG1LF_0LE---_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_62 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_1RD0RE_1RG0RF_1LD---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_1LD0LE_1LG0LF_1RD---_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_63 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_1RD0RE_1RG1RF_0RE---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_1LD0LE_1LG1LF_0LE---_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_64 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_1RG0RE_1RG1RF_0RE---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_1LG0LE_1LG1LF_0LE---_0LA1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_65 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_1RG0RE_1RG1RF_0RE---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_1LG0LE_1LG1LF_0LE---_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_66 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1RC_1RG0RE_1RG1RF_1LG---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1LC_1LG0LE_1LG1LF_1RG---_0LA1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_67 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LD1LC_1LE0RF_1RD0LA_---1RG_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RD1RC_1RE0LF_1LD0RA_---1LG_0LG1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_68 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RF0LD_0LE1LC_1LA0RC_1RA1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LF0RD_0RE1RC_1RA0LC_1LA1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_69 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1LD_0LE0RE_1LF0RA_1RA0LF_1RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1LG_---1RD_0RE0LE_1RF0LA_1LA0RF_1LE1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_70 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LE1RD_1LC0RD_0RF0RA_1RC1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RE1LD_1RC0LD_0LF0LA_1LC1LA_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_71 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1RC0LE_1LF0RA_0LD0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1LC0RE_1RF0LA_0RD0RA_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_72 : ~halts (TM_from_str "1RB0LB_0RC0LB_0RD1RE_0LE0RE_1LF0RA_1LG---_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0RB_0LD1LE_0RE0LE_1RF0LA_1RG---_1LD1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_73 : ~halts (TM_from_str "1RB0LB_0RC0LC_0LD0RA_0LE1LA_1RE0RF_1LC0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0RC_0RD0LA_0RE1RA_1LE0LF_1RC0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_74 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA1RG_1RC1LE_0LA0RF_---1RD_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RA1LG_1LC1RE_0RA0LF_---1LD_1LB1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_75 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD0RF_1LE1RG_1RC0LB_---1RD_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD0LF_1RE1LG_1LC0RB_---1LD_1LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_76 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RB_1LE1LA_1LF1LC_1RG0LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD1LB_1RE1RA_1RF1RC_1LG0RE_---0LB") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_77 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD---_1LE0LE_1LA1LD_0RG1LC_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LF_1LD---_1RE0RE_1RA1RD_0LG1RC_0LA0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_78 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LD1LE_0LF1LA_1RG1RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RD1RE_0RF1RA_1LG1LD_1LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_79 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LD1LE_0LF1LA_1RG1RD_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RD1RE_0RF1RA_1LG1LD_1LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_80 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LD1LE_0LF1LA_1RG1RD_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RD1RE_0RF1RA_1LG1LD_1LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_81 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LE1LA_0LF1LD_1RG1RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RE1RA_0RF1RD_1LG1LD_1LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_82 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LE1LA_0LF1LD_1RG1RD_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RE1RA_0RF1RD_1LG1LD_1LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_83 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LE1LA_0LF1LD_1RG1RD_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RE1RA_0RF1RD_1LG1LD_1LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_008_84 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RB_1LE---_0LA0RF_1RC0LB_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1LB_1RE---_0RA0LF_1LC0RB_0LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_85 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0RD_1RE0LA_1RC1RF_1RD0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0LD_1LE0RA_1LC1LF_1LD0LG_1LD---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_008_86 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0RE_1RF0LA_1RF---_1RC1RG_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0LE_1LF0RA_1LF---_1LC1LG_1LD0LG") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_87 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0RF_1LE1LB_0RG0LA_---1RA_1LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RD_1RD0LF_1RE1RB_0LG0RA_---1LA_1RC1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_88 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RF_1LE0RG_0LA0RA_---1RG_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RD_1RD1LF_1RE0LG_0RA0LA_---1LG_1RC1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_89 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RG_1LA1RA_0LF0RD_0LD0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LG_1RA1LA_0RF0LD_0RD0RC_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_90 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD1RG_1LA0RG_1LF1RA_1RD1LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD1LG_1RA0LG_1RF1LA_1LD1RA_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_91 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LD0LE_1RG---_0LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0RD0RE_1LG---_0RC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_92 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LD0LE_1RG---_1RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0RD0RE_1LG---_1LB1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_93 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RB_1LA---_0RF0LA_---0RG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LB_1RA---_0LF0RA_---0LG_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_94 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RB_1LA---_0RF0LA_---0RG_1RE1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LB_1RA---_0LF0RA_---0LG_1LE1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_95 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RB_1LA---_1RF0LA_---1LG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LB_1RA---_1LF0RA_---1RG_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_008_96 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RB_1LA0RG_1RF0LA_---1LD_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LB_1RA0LG_1LF0RA_---1RD_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_97 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1RF_1LE0RG_0LA0LB_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1LF_1RE0LG_0RA0RB_0LD---_0LC1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_008_98 : ~halts (TM_from_str "1RB0LB_0RC1RC_0LD1RF_1LE0RG_0LA0LD_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1LC_0RD1LF_1RE0LG_0RA0RD_0LD---_0LC1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_008_99 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LC0LD_1RA0LF_0LG0RB_---1LE_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1LE_1RC0RD_1LA0RF_0RG0LB_---1RE_1LD0LG") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
