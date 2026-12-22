(* FAR7_058.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 58/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (35%uint63, 6%uint63); (36%uint63, 7%uint63); (37%uint63, 8%uint63); (38%uint63, 9%uint63); (60%uint63, 10%uint63); (60%uint63, 10%uint63); (11%uint63, 16%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (12%uint63, 21%uint63); (12%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (13%uint63, 26%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (13%uint63, 29%uint63); (13%uint63, 30%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (14%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 46%uint63); (11%uint63, 31%uint63); (11%uint63, 32%uint63); (11%uint63, 33%uint63); (11%uint63, 34%uint63); (15%uint63, 47%uint63); (15%uint63, 48%uint63); (15%uint63, 49%uint63); (15%uint63, 50%uint63); (15%uint63, 51%uint63); (13%uint63, 61%uint63); (13%uint63, 62%uint63); (13%uint63, 62%uint63); (35%uint63, 52%uint63); (35%uint63, 53%uint63); (35%uint63, 54%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63); (36%uint63, 56%uint63); (36%uint63, 57%uint63); (36%uint63, 58%uint63); (36%uint63, 58%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (15%uint63, 51%uint63); (11%uint63, 34%uint63); (14%uint63, 59%uint63); (14%uint63, 59%uint63); (38%uint63, 9%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (40%uint63, 6%uint63); (41%uint63, 7%uint63); (42%uint63, 8%uint63); (43%uint63, 9%uint63); (62%uint63, 10%uint63); (62%uint63, 10%uint63); (11%uint63, 16%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (12%uint63, 21%uint63); (12%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (13%uint63, 26%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (13%uint63, 29%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (14%uint63, 32%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (14%uint63, 35%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (15%uint63, 53%uint63); (15%uint63, 54%uint63); (15%uint63, 55%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 46%uint63); (11%uint63, 36%uint63); (11%uint63, 37%uint63); (11%uint63, 38%uint63); (11%uint63, 39%uint63); (13%uint63, 56%uint63); (13%uint63, 57%uint63); (13%uint63, 57%uint63); (41%uint63, 59%uint63); (41%uint63, 60%uint63); (41%uint63, 61%uint63); (41%uint63, 61%uint63); (40%uint63, 47%uint63); (40%uint63, 48%uint63); (40%uint63, 49%uint63); (40%uint63, 50%uint63); (40%uint63, 50%uint63); (14%uint63, 58%uint63); (14%uint63, 58%uint63); (15%uint63, 55%uint63); (42%uint63, 8%uint63); (42%uint63, 8%uint63); (42%uint63, 8%uint63); (11%uint63, 39%uint63); (62%uint63, 10%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (27%uint63, 21%uint63); (41%uint63, 23%uint63); (41%uint63, 26%uint63); (41%uint63, 29%uint63); (41%uint63, 31%uint63); (41%uint63, 37%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (35%uint63, 22%uint63); (54%uint63, 24%uint63); (43%uint63, 25%uint63); (14%uint63, 28%uint63); (54%uint63, 30%uint63); (56%uint63, 33%uint63); (50%uint63, 34%uint63); (15%uint63, 40%uint63); (56%uint63, 36%uint63); (14%uint63, 32%uint63); (56%uint63, 39%uint63); (15%uint63, 51%uint63); (54%uint63, 42%uint63); (35%uint63, 45%uint63); (41%uint63, 53%uint63); (54%uint63, 48%uint63); (56%uint63, 47%uint63); (15%uint63, 57%uint63); (54%uint63, 52%uint63); (16%uint63, 61%uint63); (50%uint63, 49%uint63); (14%uint63, 38%uint63); (41%uint63, 58%uint63); (15%uint63, 63%uint63); (54%uint63, 60%uint63); (15%uint63, 63%uint63); (54%uint63, 52%uint63); (14%uint63, 44%uint63); (35%uint63, 45%uint63); (50%uint63, 34%uint63); (16%uint63, 61%uint63); (14%uint63, 46%uint63); (43%uint63, 25%uint63); (41%uint63, 26%uint63); (56%uint63, 62%uint63); (41%uint63, 58%uint63); (16%uint63, 61%uint63); (43%uint63, 25%uint63); (15%uint63, 63%uint63); (14%uint63, 28%uint63); (17%uint63, 7%uint63); (54%uint63, 52%uint63); (16%uint63, 61%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (32%uint63, 21%uint63); (47%uint63, 24%uint63); (47%uint63, 27%uint63); (47%uint63, 30%uint63); (47%uint63, 36%uint63); (47%uint63, 44%uint63); (47%uint63, 44%uint63); (47%uint63, 44%uint63); (47%uint63, 44%uint63); (47%uint63, 44%uint63); (43%uint63, 22%uint63); (55%uint63, 23%uint63); (14%uint63, 28%uint63); (51%uint63, 25%uint63); (61%uint63, 26%uint63); (14%uint63, 33%uint63); (62%uint63, 29%uint63); (15%uint63, 41%uint63); (61%uint63, 31%uint63); (62%uint63, 34%uint63); (14%uint63, 37%uint63); (59%uint63, 42%uint63); (15%uint63, 49%uint63); (61%uint63, 35%uint63); (14%uint63, 39%uint63); (62%uint63, 38%uint63); (15%uint63, 53%uint63); (61%uint63, 40%uint63); (15%uint63, 56%uint63); (14%uint63, 46%uint63); (16%uint63, 52%uint63); (43%uint63, 48%uint63); (47%uint63, 58%uint63); (62%uint63, 45%uint63); (61%uint63, 50%uint63); (15%uint63, 56%uint63); (59%uint63, 63%uint63); (55%uint63, 54%uint63); (16%uint63, 52%uint63); (14%uint63, 46%uint63); (47%uint63, 58%uint63); (17%uint63, 7%uint63); (16%uint63, 52%uint63); (14%uint63, 28%uint63); (47%uint63, 27%uint63); (16%uint63, 52%uint63); (61%uint63, 50%uint63); (51%uint63, 60%uint63); (59%uint63, 42%uint63); (61%uint63, 26%uint63); (47%uint63, 27%uint63); (47%uint63, 58%uint63); (43%uint63, 48%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (25%uint63, 21%uint63); (44%uint63, 23%uint63); (44%uint63, 29%uint63); (44%uint63, 31%uint63); (44%uint63, 32%uint63); (44%uint63, 38%uint63); (44%uint63, 55%uint63); (44%uint63, 55%uint63); (44%uint63, 55%uint63); (44%uint63, 55%uint63); (37%uint63, 22%uint63); (54%uint63, 24%uint63); (50%uint63, 27%uint63); (14%uint63, 26%uint63); (49%uint63, 45%uint63); (15%uint63, 40%uint63); (57%uint63, 28%uint63); (14%uint63, 30%uint63); (60%uint63, 33%uint63); (15%uint63, 48%uint63); (60%uint63, 39%uint63); (60%uint63, 43%uint63); (63%uint63, 35%uint63); (15%uint63, 56%uint63); (14%uint63, 34%uint63); (15%uint63, 59%uint63); (44%uint63, 58%uint63); (60%uint63, 51%uint63); (63%uint63, 42%uint63); (16%uint63, 62%uint63); (15%uint63, 59%uint63); (14%uint63, 36%uint63); (63%uint63, 47%uint63); (49%uint63, 61%uint63); (37%uint63, 46%uint63); (54%uint63, 24%uint63); (14%uint63, 41%uint63); (16%uint63, 62%uint63); (49%uint63, 45%uint63); (44%uint63, 58%uint63); (63%uint63, 53%uint63); (15%uint63, 59%uint63); (14%uint63, 52%uint63); (44%uint63, 29%uint63); (60%uint63, 51%uint63); (16%uint63, 62%uint63); (44%uint63, 29%uint63); (50%uint63, 27%uint63); (16%uint63, 62%uint63); (44%uint63, 58%uint63); (37%uint63, 46%uint63); (17%uint63, 7%uint63); (44%uint63, 29%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (33%uint63, 21%uint63); (56%uint63, 23%uint63); (56%uint63, 26%uint63); (56%uint63, 29%uint63); (56%uint63, 30%uint63); (56%uint63, 37%uint63); (56%uint63, 49%uint63); (56%uint63, 55%uint63); (56%uint63, 55%uint63); (56%uint63, 55%uint63); (53%uint63, 22%uint63); (13%uint63, 24%uint63); (57%uint63, 25%uint63); (14%uint63, 32%uint63); (13%uint63, 28%uint63); (57%uint63, 27%uint63); (13%uint63, 35%uint63); (14%uint63, 34%uint63); (57%uint63, 31%uint63); (57%uint63, 36%uint63); (13%uint63, 39%uint63); (15%uint63, 43%uint63); (58%uint63, 44%uint63); (15%uint63, 48%uint63); (14%uint63, 40%uint63); (13%uint63, 41%uint63); (57%uint63, 38%uint63); (13%uint63, 46%uint63); (14%uint63, 45%uint63); (15%uint63, 52%uint63); (14%uint63, 50%uint63); (13%uint63, 51%uint63); (16%uint63, 63%uint63); (53%uint63, 54%uint63); (15%uint63, 61%uint63); (14%uint63, 60%uint63); (13%uint63, 51%uint63); (16%uint63, 63%uint63); (57%uint63, 42%uint63); (15%uint63, 61%uint63); (14%uint63, 60%uint63); (16%uint63, 63%uint63); (56%uint63, 59%uint63); (13%uint63, 62%uint63); (57%uint63, 47%uint63); (58%uint63, 44%uint63); (56%uint63, 59%uint63); (58%uint63, 44%uint63); (57%uint63, 25%uint63); (15%uint63, 61%uint63); (16%uint63, 63%uint63); (14%uint63, 32%uint63); (17%uint63, 7%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (31%uint63, 21%uint63); (47%uint63, 23%uint63); (47%uint63, 26%uint63); (47%uint63, 29%uint63); (47%uint63, 32%uint63); (47%uint63, 38%uint63); (47%uint63, 53%uint63); (47%uint63, 59%uint63); (47%uint63, 62%uint63); (47%uint63, 62%uint63); (44%uint63, 22%uint63); (57%uint63, 25%uint63); (49%uint63, 24%uint63); (61%uint63, 28%uint63); (14%uint63, 30%uint63); (54%uint63, 27%uint63); (61%uint63, 35%uint63); (14%uint63, 33%uint63); (54%uint63, 34%uint63); (15%uint63, 43%uint63); (56%uint63, 48%uint63); (54%uint63, 36%uint63); (15%uint63, 45%uint63); (61%uint63, 39%uint63); (14%uint63, 37%uint63); (61%uint63, 40%uint63); (15%uint63, 51%uint63); (54%uint63, 41%uint63); (14%uint63, 42%uint63); (14%uint63, 46%uint63); (61%uint63, 52%uint63); (15%uint63, 58%uint63); (16%uint63, 60%uint63); (47%uint63, 23%uint63); (16%uint63, 60%uint63); (15%uint63, 58%uint63); (56%uint63, 48%uint63); (44%uint63, 50%uint63); (47%uint63, 23%uint63); (57%uint63, 25%uint63); (16%uint63, 60%uint63); (14%uint63, 55%uint63); (54%uint63, 63%uint63); (47%uint63, 23%uint63); (15%uint63, 58%uint63); (56%uint63, 48%uint63); (47%uint63, 26%uint63); (16%uint63, 60%uint63); (54%uint63, 63%uint63); (17%uint63, 7%uint63); (47%uint63, 26%uint63); (54%uint63, 63%uint63); (61%uint63, 52%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (45%uint63, 23%uint63); (45%uint63, 28%uint63); (45%uint63, 30%uint63); (45%uint63, 33%uint63); (45%uint63, 36%uint63); (45%uint63, 53%uint63); (45%uint63, 60%uint63); (45%uint63, 60%uint63); (45%uint63, 60%uint63); (37%uint63, 22%uint63); (61%uint63, 24%uint63); (46%uint63, 25%uint63); (14%uint63, 29%uint63); (61%uint63, 27%uint63); (49%uint63, 41%uint63); (14%uint63, 31%uint63); (58%uint63, 32%uint63); (15%uint63, 43%uint63); (58%uint63, 35%uint63); (15%uint63, 51%uint63); (61%uint63, 34%uint63); (58%uint63, 40%uint63); (14%uint63, 38%uint63); (61%uint63, 39%uint63); (58%uint63, 47%uint63); (45%uint63, 56%uint63); (15%uint63, 59%uint63); (14%uint63, 44%uint63); (61%uint63, 42%uint63); (37%uint63, 48%uint63); (14%uint63, 50%uint63); (16%uint63, 6%uint63); (15%uint63, 62%uint63); (49%uint63, 54%uint63); (45%uint63, 56%uint63); (61%uint63, 52%uint63); (61%uint63, 24%uint63); (49%uint63, 41%uint63); (15%uint63, 62%uint63); (16%uint63, 6%uint63); (14%uint63, 57%uint63); (58%uint63, 55%uint63); (37%uint63, 48%uint63); (61%uint63, 52%uint63); (46%uint63, 63%uint63); (15%uint63, 62%uint63); (45%uint63, 56%uint63); (16%uint63, 6%uint63); (58%uint63, 55%uint63); (45%uint63, 28%uint63); (16%uint63, 6%uint63); (61%uint63, 27%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (32%uint63, 21%uint63); (50%uint63, 23%uint63); (50%uint63, 26%uint63); (50%uint63, 31%uint63); (50%uint63, 33%uint63); (50%uint63, 39%uint63); (50%uint63, 56%uint63); (50%uint63, 60%uint63); (50%uint63, 60%uint63); (50%uint63, 60%uint63); (49%uint63, 22%uint63); (62%uint63, 24%uint63); (55%uint63, 25%uint63); (14%uint63, 28%uint63); (62%uint63, 27%uint63); (55%uint63, 29%uint63); (14%uint63, 30%uint63); (15%uint63, 40%uint63); (62%uint63, 35%uint63); (15%uint63, 42%uint63); (55%uint63, 34%uint63); (54%uint63, 43%uint63); (55%uint63, 37%uint63); (62%uint63, 38%uint63); (14%uint63, 36%uint63); (15%uint63, 48%uint63); (62%uint63, 44%uint63); (14%uint63, 41%uint63); (55%uint63, 45%uint63); (16%uint63, 61%uint63); (15%uint63, 52%uint63); (16%uint63, 61%uint63); (49%uint63, 47%uint63); (14%uint63, 46%uint63); (62%uint63, 51%uint63); (15%uint63, 53%uint63); (62%uint63, 24%uint63); (16%uint63, 61%uint63); (50%uint63, 23%uint63); (54%uint63, 58%uint63); (14%uint63, 57%uint63); (16%uint63, 61%uint63); (16%uint63, 61%uint63); (54%uint63, 43%uint63); (50%uint63, 23%uint63); (55%uint63, 59%uint63); (15%uint63, 53%uint63); (49%uint63, 47%uint63); (62%uint63, 51%uint63); (55%uint63, 63%uint63); (17%uint63, 7%uint63); (50%uint63, 26%uint63); (62%uint63, 51%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (28%uint63, 21%uint63); (50%uint63, 23%uint63); (50%uint63, 26%uint63); (50%uint63, 31%uint63); (50%uint63, 33%uint63); (50%uint63, 38%uint63); (50%uint63, 53%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (45%uint63, 22%uint63); (52%uint63, 24%uint63); (59%uint63, 25%uint63); (14%uint63, 27%uint63); (60%uint63, 29%uint63); (59%uint63, 32%uint63); (15%uint63, 41%uint63); (43%uint63, 39%uint63); (14%uint63, 30%uint63); (15%uint63, 46%uint63); (59%uint63, 34%uint63); (60%uint63, 37%uint63); (59%uint63, 36%uint63); (60%uint63, 44%uint63); (15%uint63, 56%uint63); (60%uint63, 49%uint63); (14%uint63, 35%uint63); (59%uint63, 42%uint63); (45%uint63, 47%uint63); (15%uint63, 62%uint63); (16%uint63, 6%uint63); (60%uint63, 51%uint63); (43%uint63, 39%uint63); (14%uint63, 40%uint63); (50%uint63, 54%uint63); (16%uint63, 6%uint63); (52%uint63, 61%uint63); (15%uint63, 62%uint63); (14%uint63, 48%uint63); (43%uint63, 58%uint63); (14%uint63, 57%uint63); (50%uint63, 26%uint63); (59%uint63, 55%uint63); (59%uint63, 25%uint63); (60%uint63, 51%uint63); (16%uint63, 6%uint63); (15%uint63, 62%uint63); (45%uint63, 47%uint63); (50%uint63, 54%uint63); (50%uint63, 26%uint63); (14%uint63, 27%uint63); (16%uint63, 6%uint63); (59%uint63, 55%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 3%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (4%uint63, 37%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (21%uint63, 39%uint63); (21%uint63, 40%uint63); (21%uint63, 41%uint63); (21%uint63, 42%uint63); (21%uint63, 43%uint63); (21%uint63, 44%uint63); (21%uint63, 45%uint63); (21%uint63, 46%uint63); (21%uint63, 46%uint63); (5%uint63, 48%uint63); (6%uint63, 53%uint63); (7%uint63, 54%uint63); (8%uint63, 55%uint63); (9%uint63, 62%uint63); (10%uint63, 63%uint63); (11%uint63, 63%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (49%uint63, 14%uint63); (47%uint63, 48%uint63); (21%uint63, 41%uint63); (49%uint63, 14%uint63); (49%uint63, 14%uint63); (49%uint63, 14%uint63); (50%uint63, 48%uint63); (51%uint63, 48%uint63); (52%uint63, 48%uint63); (4%uint63, 36%uint63); (29%uint63, 20%uint63); (26%uint63, 56%uint63); (49%uint63, 14%uint63); (49%uint63, 14%uint63); (49%uint63, 14%uint63); (59%uint63, 48%uint63); (60%uint63, 48%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 4%uint63); (24%uint63, 5%uint63); (26%uint63, 6%uint63); (29%uint63, 7%uint63); (30%uint63, 8%uint63); (34%uint63, 9%uint63); (35%uint63, 10%uint63); (35%uint63, 10%uint63); (11%uint63, 12%uint63); (49%uint63, 15%uint63); (11%uint63, 14%uint63); (51%uint63, 28%uint63); (18%uint63, 16%uint63); (19%uint63, 17%uint63); (24%uint63, 22%uint63); (11%uint63, 27%uint63); (11%uint63, 31%uint63); (34%uint63, 25%uint63); (30%uint63, 20%uint63); (26%uint63, 23%uint63); (29%uint63, 21%uint63); (11%uint63, 33%uint63); (35%uint63, 10%uint63); (11%uint63, 36%uint63); (53%uint63, 28%uint63); (18%uint63, 32%uint63); (11%uint63, 41%uint63); (11%uint63, 43%uint63); (54%uint63, 28%uint63); (19%uint63, 40%uint63); (57%uint63, 28%uint63); (11%uint63, 43%uint63); (11%uint63, 43%uint63); (59%uint63, 28%uint63); (34%uint63, 25%uint63); (30%uint63, 37%uint63); (26%uint63, 45%uint63); (24%uint63, 39%uint63); (59%uint63, 28%uint63); (24%uint63, 22%uint63); (59%uint63, 28%uint63); (51%uint63, 28%uint63); (29%uint63, 38%uint63); (24%uint63, 22%uint63); (24%uint63, 22%uint63); (24%uint63, 22%uint63); (11%uint63, 44%uint63); (51%uint63, 28%uint63); (11%uint63, 50%uint63); (51%uint63, 28%uint63); (11%uint63, 52%uint63); (11%uint63, 55%uint63); (51%uint63, 28%uint63); (49%uint63, 15%uint63); (11%uint63, 55%uint63); (24%uint63, 22%uint63); (11%uint63, 55%uint63); (49%uint63, 15%uint63); (49%uint63, 15%uint63); (49%uint63, 15%uint63); (19%uint63, 42%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (60%uint63, 3%uint63); (17%uint63, 7%uint63); (61%uint63, 6%uint63); (9%uint63, 45%uint63); (27%uint63, 8%uint63); (11%uint63, 45%uint63); (12%uint63, 45%uint63); (61%uint63, 10%uint63); (28%uint63, 31%uint63); (61%uint63, 13%uint63); (61%uint63, 14%uint63); (29%uint63, 32%uint63); (30%uint63, 33%uint63); (39%uint63, 38%uint63); (18%uint63, 45%uint63); (62%uint63, 23%uint63); (61%uint63, 15%uint63); (34%uint63, 45%uint63); (35%uint63, 45%uint63); (36%uint63, 45%uint63); (37%uint63, 45%uint63); (27%uint63, 16%uint63); (48%uint63, 46%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (63%uint63, 40%uint63); (63%uint63, 41%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (50%uint63, 45%uint63); (51%uint63, 45%uint63); (52%uint63, 45%uint63); (61%uint63, 24%uint63); (61%uint63, 25%uint63); (61%uint63, 26%uint63); (61%uint63, 26%uint63); (53%uint63, 45%uint63); (63%uint63, 54%uint63); (27%uint63, 19%uint63); (27%uint63, 20%uint63); (27%uint63, 21%uint63); (27%uint63, 22%uint63); (37%uint63, 45%uint63); (9%uint63, 45%uint63); (59%uint63, 45%uint63); (59%uint63, 45%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (61%uint63, 55%uint63); (61%uint63, 56%uint63); (61%uint63, 57%uint63); (61%uint63, 58%uint63); (27%uint63, 44%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (61%uint63, 58%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (36%uint63, 4%uint63); (44%uint63, 5%uint63); (15%uint63, 8%uint63); (16%uint63, 12%uint63); (7%uint63, 46%uint63); (44%uint63, 9%uint63); (10%uint63, 46%uint63); (20%uint63, 39%uint63); (44%uint63, 13%uint63); (44%uint63, 14%uint63); (11%uint63, 46%uint63); (21%uint63, 42%uint63); (22%uint63, 43%uint63); (63%uint63, 19%uint63); (63%uint63, 31%uint63); (35%uint63, 45%uint63); (44%uint63, 17%uint63); (16%uint63, 23%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (18%uint63, 46%uint63); (48%uint63, 55%uint63); (49%uint63, 56%uint63); (49%uint63, 56%uint63); (44%uint63, 24%uint63); (44%uint63, 25%uint63); (44%uint63, 26%uint63); (44%uint63, 26%uint63); (16%uint63, 37%uint63); (16%uint63, 38%uint63); (16%uint63, 40%uint63); (16%uint63, 41%uint63); (63%uint63, 47%uint63); (36%uint63, 4%uint63); (27%uint63, 46%uint63); (28%uint63, 46%uint63); (50%uint63, 46%uint63); (29%uint63, 46%uint63); (30%uint63, 46%uint63); (51%uint63, 46%uint63); (52%uint63, 46%uint63); (36%uint63, 4%uint63); (53%uint63, 46%uint63); (7%uint63, 58%uint63); (16%uint63, 54%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (44%uint63, 59%uint63); (44%uint63, 60%uint63); (44%uint63, 61%uint63); (44%uint63, 62%uint63); (30%uint63, 46%uint63); (53%uint63, 46%uint63); (53%uint63, 46%uint63); (16%uint63, 54%uint63); (7%uint63, 58%uint63); (22%uint63, 43%uint63); (22%uint63, 43%uint63); (22%uint63, 43%uint63); (22%uint63, 43%uint63); (36%uint63, 4%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_058_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RF_1LE0LF_0LA0LB_1LG---_0RG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LF_1RE0RF_0RA0RB_1RG---_0LG0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LA0LB_0LF0RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RA0RB_0RF0LD_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LA0LB_1LB---_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RA0RB_1RB---_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LA0LB_1LF0LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RA0RB_1RF0RA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LA0LB_1LF0RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RA0RB_1RF0LA_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LF0LB_1LB1LE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RF0RB_1RB1RE_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0LF0LB_1LB1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0RF0RB_1RB1LG_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RG_1LE0LF_0RF0LB_1LB1LG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LG_1RE0RF_0LF0RB_1RB1RG_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1LA_1LB1RE_1RG0LF_1LC0LC_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1RA_1RB1LE_1LG0RF_1RC0RC_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_09 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_0LF0RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_0RF0LD_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LB---_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RB---_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LB0RE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RB0LE_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LB1RA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RB1LA_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_13 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LB1RB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RB1LB_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LF0LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RF0RA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_15 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LA0LB_1LF0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RA0RB_1RF0LA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_16 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RG_1LE0LF_0LF0LB_1LB1LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LG_1RE0RF_0RF0RB_1RB1RE_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_17 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RA_1RG0LA_0RF1LE_---0LC_0RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LA_1LG0RA_0LF1RE_---0RC_0LE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_18 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RA_1RG0LA_0RF1LE_---0LC_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LA_1LG0RA_0LF1RE_---0RC_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RA_1RG0LA_0RF1LE_---0LC_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LA_1LG0RA_0LF1RE_---0RC_1LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_20 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RB_1LA0LC_1RF0LD_---0RG_0RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LB_1RA0RC_1LF0RD_---0LG_0LE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_21 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RG_1LF1LE_0RE0RF_1RC0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LG_1RF1RE_0LE0LF_1LC0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_22 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LB0LF_0LA0RF_---1LG_0LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RB0RF_0RA0LF_---1RG_0RB0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LB0LF_0LA0RF_---1LG_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RB0RF_0RA0LF_---1RG_0RB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_24 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LB0LG_0LA0RF_---1LG_0LB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RB0RG_0RA0LF_---1RG_0RB1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_25 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB0LF_0LA0LB_0LA0LG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB0RF_0RA0RB_0RA0RG_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_26 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB0LF_0LA0LB_0LA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB0RF_0RA0RB_0RA0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_27 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB0LF_0LA0LB_0LA1LG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB0RF_0RA0RB_0RA1RG_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_28 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB0LF_0LA0LB_0LA1LG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB0RF_0RA0RB_0RA1RG_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_29 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB0LF_1RF0LB_0LA1LG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB0RF_1LF0RB_0RA1RG_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_30 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB1LF_0LA0LB_0LA0RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB1RF_0RA0RB_0RA0LG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_31 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RF_1LB1LF_0RD0LB_0LA0RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LF_1RB1RF_0LD0RB_0RA0LG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_32 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0LA0LB_---1LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0RA0RB_---1RB_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_33 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0LA0LB_---1LG_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0RA0RB_---1RG_0RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_34 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0LA0LB_0LD0RF_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0RA0RB_0RD0LF_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_35 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0LA0LB_0RE1LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0RA0RB_0LE1RB_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_36 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0LA0LB_1RB1LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0RA0RB_1LB1RB_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_37 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_0RF0LB_---1LG_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_0LF0RB_---1RG_0RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_38 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LB0LF_1RF0LB_---1LG_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RB0RF_1LF0RB_---1RG_0RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_39 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RF_1LB0LF_0LA0LB_1RC0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LF_1RB0RF_0RA0RB_1LC0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_40 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RF_1LB1LF_0LA0LB_1RC0RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LF_1RB1RF_0RA0RB_1LC0LG_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_41 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RG_1LB0LF_0LA0LB_---1LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LG_1RB0RF_0RA0RB_---1RB_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_42 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RG_1LB0LF_0LA0LB_0LD0RF_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LG_1RB0RF_0RA0RB_0RD0LF_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_43 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RF_0LE---_1LF0LC_1LA1LG_0RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0LF_0RE---_1RF0RC_1RA1RG_0LE1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_44 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_1RE0LC_0RF0LF_0RA0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RD_1LE0RC_0LF0RF_0LA0LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_45 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_1LA1RD_1LD0LA_0RG0RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LF_1RA1LD_1RD0RA_0LG0LE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_46 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_1LA1RD_1LD0LA_1RG0RE_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LF_1RA1LD_1RD0RA_1LG0LE_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_47 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_1LA1RD_1LD0LA_1RG0RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LF_1RA1LD_1RD0RA_1LG0LE_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_48 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RG_1LA1RD_0LF1LF_0RD0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LG_1RA1LD_0RF1RF_0LD0RA_---1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_49 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LC_1RE1RF_1LA0LE_---0RG_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1RC_1LE1LF_1RA0RE_---0LG_1RG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_50 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LA1RD_0LF1LF_0RD0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LG_1RA1LD_0RF1RF_0LD0RA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_51 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_0RG1LE_0LF0LA_1LA1RF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_0LG1RE_0RF0RA_1RA1LF_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_52 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LE0LD_1LA1RF_1RA0RF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RE0RD_1RA1LF_1LA0LF_0RE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_53 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LE0LD_1LA1RF_1RA0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RE0RD_1RA1LF_1LA0LF_0LE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_54 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LE0LD_1LA1RF_1RA0RF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RE0RD_1RA1LF_1LA0LF_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_55 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LE0LD_1LA1RF_1RA0RF_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RE0RD_1RA1LF_1LA0LF_1RE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_56 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LE0LD_1LA1RF_1RA0RF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RE0RD_1RA1LF_1LA0LF_1LF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_57 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_0LE0LD_1LA1RF_1RA0RF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_0RE0RD_1RA1LF_1LA0LF_1RA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_58 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_0LE0LD_1LA1RF_1RA0RF_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_0RE0RD_1RA1LF_1LA0LF_1RB---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_59 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_0LE0LD_1LA1RF_1RA0RF_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_0RE0RD_1RA1LF_1LA0LF_1RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_60 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RD_1LA1RD_0LD0LA_0RG1LC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD0LD_1RA1LD_0RD0RA_0LG1RC_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_61 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RD_1LA1RD_0LD0LA_0RG1LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD0LD_1RA1LD_0RD0RA_0LG1RE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_62 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RD_1LA1RD_0RF0LA_0RG1LC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD0LD_1RA1LD_0LF0RA_0LG1RC_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_63 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LF_1RE0LB_1LA0LA_1RG0RC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0RF_1LE0RB_1RA0RA_1LG0LC_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_64 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LC0LD_---1LE_1LA1LB_1RC1RG_1LA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RC0RD_---1RE_1RA1RB_1LC1LG_1RA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_65 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LC0LD_---1LE_1LA1LB_1RC1RG_1LD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RC0RD_---1RE_1RA1RB_1LC1LG_1RD1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_66 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LA_---0LA_1LA1LB_1RD1RG_1LA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RA_---0RA_1RA1RB_1LD1LG_1RA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_67 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_0LE1LA_0LA0LB_0RD0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_0RE1RA_0RA0RB_0LD0LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_68 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RE_1LA0LA_0LD0LB_0RG---_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LE_1RA0RA_0RD0RB_0LG---_0RA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_69 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LA0RE_0RG1LB_---0RC_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0RA_1RA0LE_0LG1RB_---0LC_1LA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_70 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD0RA_1LA1RD_0LC0RF_---0LE_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD0LA_1RA1LD_0RC0LF_---0RE_1LE0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_71 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD---_1LE1LA_1LF0LF_1RA0LD_0RF1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD---_1RE1RA_1RF0RF_1LA0RD_0LF1LF") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_72 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0LF_1RE0LA_1LA1LD_1RD1LF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD0RF_1LE0RA_1RA1RD_1LD1RF_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_73 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_---0LE_1LB1LF_0LB1LG_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LA_---0RE_1RB1RF_0RB1RG_1LD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_74 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RC_1LF1RE_1LA0LA_0LD1RF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LC_1RF1LE_1RA0RA_0RD1LF_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_75 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LA_1LA1RC_1RG1LF_1LE1LC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0RA_1RA1LC_1LG1RF_1RE1RC_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_76 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LA_1LA1RF_1RG1LF_1LE0LA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0RA_1RA1LF_1LG1RF_1RE0RA_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_77 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RE_1LC1LA_1RF0LD_---0RA_0RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LE_1RC1RA_1LF0RD_---0LA_0LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_78 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RF_1LA0LD_0LD1LC_---1RA_0RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LF_1RA0RD_0RD1RC_---1LA_0LB1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_79 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LD_1LA1RF_1RG1LF_1LE0LA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RD_1RA1LF_1LG1RF_1RE0RA_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_80 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LF_0LD0RC_1LE0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RF_0RD0LC_1RE0LA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_81 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LF_0LD0RC_1LE0RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RF_0RD0LC_1RE0LA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_82 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LA_1RF0RA_1LC0LB_---0RG_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0RA_1LF0LA_1RC0RB_---0LG_1LD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_83 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_0LA0LG_---0RD_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LC_0LF0RA_0RA0RG_---0LD_1RA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_84 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RF_---0LA_0LA0LG_0RD0RF_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LF_---0RA_0RA0RG_0LD0LF_1RA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_85 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RF_---1LA_0LA0LB_0RE0RG_0RC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LF_---1RA_0RA0RB_0LE0LG_0LC0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_86 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RF_1LA0RG_0LD1LA_---0RG_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LF_1RA0LG_0RD1RA_---0LG_1LC0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_87 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD0RG_1RE1RD_1LF0LF_0LA0RA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD0LG_1LE1LD_1RF0RF_0RA0LA_---1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_88 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0LG_1RE1LB_0RE1RF_---1RG_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0RG_1LE1RB_0LE1LF_---1LG_1LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_89 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RC_0RF0LA_0LA0LG_---0RD_1LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LC_0LF0RA_0RA0RG_---0LD_1RA1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_90 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LE_1LC0RG_0LF0LA_0LA0RA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD0RE_1RC0LG_0RF0RA_0RA0LA_1LF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_91 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LC1RD_---1RE_1LF0LF_0LG0RA_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RC1LD_---1LE_1RF0RF_0RG0LA_1RA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_92 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0RG_1RE1RD_1LF0LF_0LA0RA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0LG_1LE1LD_1RF0RF_0RA0LA_---1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_058_93 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RA_0LA1LE_0RF0LC_---0RG_1LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LA_0RA1RE_0LF0RC_---0LG_1RC1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_94 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RG_1RF1LE_0RF0LC_---1RA_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LG_1LF1RE_0LF0RC_---1LA_1LB0RB") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_058_95 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RG0RA_1LF0LC_0RG0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LA_1LG0LA_1RF0RC_0LG0RC_---1LA") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_96 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RC_0LA1LA_1LC0LD_1LB1RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LC_0RA1RA_1RC0RD_1RB1LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_97 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RC_0LA1LA_1LC0LD_1RG0LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LC_0RA1RA_1RC0RD_1LG0RB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_058_98 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RC_0LA1LA_1LC0LD_1RG1RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LC_0RA1RA_1RC0RD_1LG1LG_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_058_99 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_0LC---_1LG0LF_1RG0RB_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0RA_0RC---_1RG0RF_1LG0LB_1RA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
