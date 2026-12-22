(* FAR7_012.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 12/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (58%uint63, 22%uint63); (59%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 51%uint63); (35%uint63, 21%uint63); (2%uint63, 52%uint63); (37%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 30%uint63); (2%uint63, 54%uint63); (2%uint63, 31%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 32%uint63); (40%uint63, 21%uint63); (43%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (42%uint63, 21%uint63); (42%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 33%uint63); (2%uint63, 36%uint63); (2%uint63, 38%uint63); (2%uint63, 46%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (31%uint63, 22%uint63); (38%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (43%uint63, 26%uint63); (44%uint63, 27%uint63); (45%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (33%uint63, 21%uint63); (2%uint63, 57%uint63); (35%uint63, 21%uint63); (2%uint63, 48%uint63); (36%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (2%uint63, 58%uint63); (37%uint63, 21%uint63); (37%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (35%uint63, 22%uint63); (36%uint63, 23%uint63); (38%uint63, 24%uint63); (42%uint63, 25%uint63); (44%uint63, 26%uint63); (45%uint63, 27%uint63); (46%uint63, 28%uint63); (47%uint63, 29%uint63); (47%uint63, 29%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 49%uint63); (2%uint63, 57%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 30%uint63); (37%uint63, 21%uint63); (2%uint63, 31%uint63); (39%uint63, 21%uint63); (2%uint63, 32%uint63); (40%uint63, 21%uint63); (2%uint63, 32%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (37%uint63, 27%uint63); (38%uint63, 28%uint63); (41%uint63, 29%uint63); (41%uint63, 29%uint63); (2%uint63, 36%uint63); (2%uint63, 39%uint63); (19%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (57%uint63, 21%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 46%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 58%uint63); (63%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 32%uint63); (45%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 60%uint63); (47%uint63, 21%uint63); (2%uint63, 60%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 49%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (45%uint63, 22%uint63); (46%uint63, 23%uint63); (47%uint63, 24%uint63); (48%uint63, 25%uint63); (49%uint63, 26%uint63); (50%uint63, 27%uint63); (51%uint63, 28%uint63); (53%uint63, 29%uint63); (53%uint63, 29%uint63); (19%uint63, 21%uint63); (56%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 38%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 40%uint63); (63%uint63, 21%uint63); (52%uint63, 21%uint63); (63%uint63, 21%uint63); (54%uint63, 21%uint63); (63%uint63, 21%uint63); (54%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 30%uint63); (2%uint63, 41%uint63); (2%uint63, 30%uint63); (33%uint63, 21%uint63); (2%uint63, 55%uint63); (36%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 57%uint63); (44%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (36%uint63, 27%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (2%uint63, 39%uint63); (19%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 31%uint63); (60%uint63, 21%uint63); (2%uint63, 31%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 50%uint63); (48%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 52%uint63); (43%uint63, 21%uint63); (2%uint63, 52%uint63); (51%uint63, 21%uint63); (2%uint63, 52%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 54%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (55%uint63, 21%uint63); (2%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (11%uint63, 5%uint63); (14%uint63, 4%uint63); (16%uint63, 8%uint63); (25%uint63, 9%uint63); (15%uint63, 7%uint63); (17%uint63, 10%uint63); (46%uint63, 18%uint63); (62%uint63, 12%uint63); (47%uint63, 19%uint63); (55%uint63, 13%uint63); (62%uint63, 26%uint63); (50%uint63, 24%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (28%uint63, 22%uint63); (29%uint63, 23%uint63); (43%uint63, 33%uint63); (44%uint63, 34%uint63); (16%uint63, 8%uint63); (16%uint63, 8%uint63); (35%uint63, 30%uint63); (36%uint63, 31%uint63); (47%uint63, 32%uint63); (55%uint63, 27%uint63); (62%uint63, 41%uint63); (50%uint63, 42%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (47%uint63, 19%uint63); (47%uint63, 19%uint63); (44%uint63, 45%uint63); (62%uint63, 48%uint63); (62%uint63, 49%uint63); (53%uint63, 39%uint63); (54%uint63, 40%uint63); (16%uint63, 8%uint63); (16%uint63, 8%uint63); (36%uint63, 51%uint63); (36%uint63, 52%uint63); (62%uint63, 41%uint63); (47%uint63, 32%uint63); (55%uint63, 60%uint63); (55%uint63, 61%uint63); (62%uint63, 49%uint63); (55%uint63, 56%uint63); (55%uint63, 58%uint63); (62%uint63, 26%uint63); (62%uint63, 26%uint63); (29%uint63, 23%uint63); (47%uint63, 19%uint63); (47%uint63, 19%uint63); (14%uint63, 38%uint63); (14%uint63, 38%uint63); (14%uint63, 21%uint63); (50%uint63, 63%uint63); (44%uint63, 45%uint63); (50%uint63, 63%uint63); (44%uint63, 45%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (55%uint63, 27%uint63); (47%uint63, 57%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (59%uint63, 30%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 37%uint63); (41%uint63, 23%uint63); (42%uint63, 23%uint63); (44%uint63, 23%uint63); (11%uint63, 5%uint63); (11%uint63, 5%uint63); (46%uint63, 23%uint63); (11%uint63, 5%uint63); (47%uint63, 23%uint63); (11%uint63, 5%uint63); (11%uint63, 5%uint63); (50%uint63, 23%uint63); (50%uint63, 23%uint63); (11%uint63, 5%uint63); (20%uint63, 29%uint63); (18%uint63, 27%uint63); (18%uint63, 27%uint63); (18%uint63, 27%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (11%uint63, 54%uint63); (11%uint63, 54%uint63); (11%uint63, 38%uint63); (11%uint63, 39%uint63); (11%uint63, 40%uint63); (11%uint63, 43%uint63); (11%uint63, 45%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (61%uint63, 4%uint63); (61%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (61%uint63, 6%uint63); (61%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (61%uint63, 10%uint63); (61%uint63, 11%uint63); (61%uint63, 16%uint63); (61%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (61%uint63, 20%uint63); (61%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (34%uint63, 24%uint63); (36%uint63, 25%uint63); (38%uint63, 26%uint63); (40%uint63, 27%uint63); (42%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (61%uint63, 53%uint63); (54%uint63, 21%uint63); (61%uint63, 55%uint63); (56%uint63, 21%uint63); (61%uint63, 57%uint63); (58%uint63, 21%uint63); (61%uint63, 59%uint63); (60%uint63, 21%uint63); (61%uint63, 62%uint63); (60%uint63, 21%uint63); (61%uint63, 63%uint63); (61%uint63, 31%uint63); (61%uint63, 63%uint63); (61%uint63, 33%uint63); (61%uint63, 63%uint63); (61%uint63, 35%uint63); (61%uint63, 37%uint63); (61%uint63, 39%uint63); (61%uint63, 39%uint63); (19%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (41%uint63, 21%uint63); (61%uint63, 50%uint63); (43%uint63, 21%uint63); (61%uint63, 51%uint63); (45%uint63, 21%uint63); (61%uint63, 52%uint63); (46%uint63, 21%uint63); (61%uint63, 52%uint63); (61%uint63, 4%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (43%uint63, 25%uint63); (45%uint63, 26%uint63); (47%uint63, 27%uint63); (49%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 52%uint63); (2%uint63, 32%uint63); (2%uint63, 54%uint63); (2%uint63, 33%uint63); (2%uint63, 56%uint63); (2%uint63, 34%uint63); (2%uint63, 57%uint63); (2%uint63, 35%uint63); (2%uint63, 58%uint63); (2%uint63, 36%uint63); (2%uint63, 58%uint63); (2%uint63, 36%uint63); (60%uint63, 21%uint63); (2%uint63, 38%uint63); (61%uint63, 21%uint63); (2%uint63, 38%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 62%uint63); (55%uint63, 21%uint63); (2%uint63, 62%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 21%uint63); (8%uint63, 44%uint63); (9%uint63, 45%uint63); (10%uint63, 46%uint63); (11%uint63, 47%uint63); (6%uint63, 2%uint63); (6%uint63, 3%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (14%uint63, 48%uint63); (15%uint63, 49%uint63); (6%uint63, 16%uint63); (6%uint63, 17%uint63); (19%uint63, 50%uint63); (20%uint63, 51%uint63); (20%uint63, 51%uint63); (6%uint63, 18%uint63); (6%uint63, 18%uint63); (59%uint63, 22%uint63); (62%uint63, 23%uint63); (62%uint63, 24%uint63); (62%uint63, 25%uint63); (62%uint63, 26%uint63); (62%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (40%uint63, 47%uint63); (6%uint63, 60%uint63); (6%uint63, 60%uint63); (41%uint63, 47%uint63); (42%uint63, 47%uint63); (43%uint63, 47%uint63); (43%uint63, 47%uint63); (31%uint63, 49%uint63); (32%uint63, 49%uint63); (32%uint63, 49%uint63); (6%uint63, 37%uint63); (6%uint63, 38%uint63); (6%uint63, 39%uint63); (6%uint63, 39%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (61%uint63, 45%uint63); (63%uint63, 45%uint63); (63%uint63, 45%uint63); (63%uint63, 45%uint63); (63%uint63, 45%uint63); (63%uint63, 45%uint63); (63%uint63, 45%uint63); (6%uint63, 52%uint63); (20%uint63, 51%uint63); (6%uint63, 30%uint63); (6%uint63, 53%uint63); (6%uint63, 33%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (39%uint63, 22%uint63); (40%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (43%uint63, 26%uint63); (44%uint63, 27%uint63); (45%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 49%uint63); (33%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (35%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 60%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 30%uint63); (59%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (61%uint63, 21%uint63); (2%uint63, 38%uint63); (61%uint63, 21%uint63); (2%uint63, 38%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 47%uint63); (51%uint63, 21%uint63); (2%uint63, 47%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (3%uint63, 2%uint63); (7%uint63, 21%uint63); (3%uint63, 4%uint63); (3%uint63, 10%uint63); (3%uint63, 11%uint63); (3%uint63, 12%uint63); (3%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (51%uint63, 22%uint63); (52%uint63, 23%uint63); (53%uint63, 24%uint63); (54%uint63, 25%uint63); (55%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (3%uint63, 38%uint63); (46%uint63, 21%uint63); (3%uint63, 40%uint63); (48%uint63, 21%uint63); (3%uint63, 42%uint63); (48%uint63, 21%uint63); (3%uint63, 42%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (3%uint63, 58%uint63); (41%uint63, 21%uint63); (3%uint63, 58%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63); (3%uint63, 30%uint63); (3%uint63, 31%uint63); (3%uint63, 32%uint63); (3%uint63, 33%uint63); (3%uint63, 34%uint63); (3%uint63, 35%uint63); (3%uint63, 36%uint63); (17%uint63, 21%uint63); (3%uint63, 36%uint63); (3%uint63, 44%uint63); (3%uint63, 45%uint63); (3%uint63, 47%uint63); (3%uint63, 49%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (31%uint63, 4%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 7%uint63); (35%uint63, 8%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (30%uint63, 60%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (33%uint63, 6%uint63); (31%uint63, 46%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (39%uint63, 23%uint63); (35%uint63, 8%uint63); (40%uint63, 49%uint63); (40%uint63, 54%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (17%uint63, 26%uint63); (40%uint63, 58%uint63); (20%uint63, 29%uint63); (17%uint63, 26%uint63); (17%uint63, 26%uint63); (40%uint63, 59%uint63); (40%uint63, 63%uint63); (12%uint63, 22%uint63); (17%uint63, 26%uint63); (12%uint63, 22%uint63); (40%uint63, 63%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (17%uint63, 38%uint63); (19%uint63, 38%uint63); (5%uint63, 16%uint63); (5%uint63, 18%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (6%uint63, 8%uint63); (4%uint63, 24%uint63); (6%uint63, 9%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (36%uint63, 38%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 33%uint63); (41%uint63, 39%uint63); (42%uint63, 40%uint63); (42%uint63, 60%uint63); (4%uint63, 62%uint63); (4%uint63, 63%uint63); (50%uint63, 38%uint63); (51%uint63, 38%uint63); (51%uint63, 38%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 27%uint63); (4%uint63, 27%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (5%uint63, 23%uint63); (5%uint63, 23%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (13%uint63, 38%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (6%uint63, 8%uint63); (10%uint63, 14%uint63); (10%uint63, 15%uint63); (6%uint63, 9%uint63); (24%uint63, 38%uint63); (25%uint63, 38%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (7%uint63, 31%uint63); (32%uint63, 38%uint63); (33%uint63, 38%uint63); (33%uint63, 38%uint63); (43%uint63, 39%uint63); (44%uint63, 42%uint63); (7%uint63, 49%uint63); (7%uint63, 53%uint63); (44%uint63, 42%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (59%uint63, 38%uint63); (60%uint63, 38%uint63); (7%uint63, 31%uint63); (60%uint63, 38%uint63); (10%uint63, 45%uint63); (7%uint63, 53%uint63); (7%uint63, 53%uint63); (7%uint63, 53%uint63); (10%uint63, 46%uint63); (44%uint63, 61%uint63); (44%uint63, 62%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (6%uint63, 47%uint63); (6%uint63, 47%uint63); (44%uint63, 42%uint63); (44%uint63, 42%uint63); (44%uint63, 42%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 12%uint63); (30%uint63, 14%uint63); (31%uint63, 16%uint63); (32%uint63, 18%uint63); (33%uint63, 20%uint63); (34%uint63, 22%uint63); (35%uint63, 25%uint63); (36%uint63, 26%uint63); (37%uint63, 27%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (4%uint63, 40%uint63); (5%uint63, 44%uint63); (39%uint63, 13%uint63); (6%uint63, 45%uint63); (41%uint63, 15%uint63); (7%uint63, 57%uint63); (42%uint63, 17%uint63); (8%uint63, 59%uint63); (43%uint63, 19%uint63); (9%uint63, 59%uint63); (43%uint63, 21%uint63); (10%uint63, 59%uint63); (11%uint63, 59%uint63); (43%uint63, 23%uint63); (43%uint63, 24%uint63); (43%uint63, 28%uint63); (11%uint63, 59%uint63); (43%uint63, 28%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63); (62%uint63, 16%uint63); (4%uint63, 40%uint63); (63%uint63, 16%uint63); (63%uint63, 16%uint63); (63%uint63, 16%uint63); (4%uint63, 40%uint63); (4%uint63, 40%uint63); (34%uint63, 22%uint63); (34%uint63, 22%uint63); (46%uint63, 45%uint63); (47%uint63, 45%uint63); (34%uint63, 22%uint63); (34%uint63, 22%uint63); (50%uint63, 45%uint63); (51%uint63, 45%uint63); (36%uint63, 26%uint63); (36%uint63, 26%uint63); (36%uint63, 26%uint63); (4%uint63, 40%uint63); (54%uint63, 59%uint63); (4%uint63, 40%uint63); (39%uint63, 13%uint63); (55%uint63, 59%uint63); (30%uint63, 60%uint63); (30%uint63, 60%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RC1LD_0RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LC1RD_0LA1LF_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RC1LD_0RA1RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LC1RD_0LA1LF_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RD1LD_0RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LD1RD_0LA1LF_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RD1LD_0RA1RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LD1RD_0LA1LF_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RF1LD_0RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LF1RD_0LA1LF_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_0RF1LD_0RA1RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_0LF1RD_0LA1LF_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_1RC1LD_0RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_1LC1RD_0LA1LF_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_1RC1LD_0RA1RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_1LC1RD_0LA1LF_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_1RF1LD_0RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_1LF1RD_0LA1LF_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RF_1LE0LA_1RF1LD_0RA1RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LF_1RE0RA_1LF1RD_0LA1LF_---1LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD1LA_1LE1RF_---1LC_1RC0LE_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD1RA_1RE1LF_---1RC_1LC0RE_0LD1LG") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_11 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LA1LD_0LE1LE_1RF1LF_0RG0RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RA1RD_0RE1RE_1LF1RF_0LG0LA_---0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_12 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RE_0LA0LG_0RA1RF_---1RC_1LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD0LE_0RA0RG_0LA1LF_---1LC_1RB0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_13 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_1LA1LE_0LD1LF_0RG0RE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_1RA1RE_0RD1RF_0LG0LE_---1LF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_14 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_1LE1LB_1RF1LC_1LF1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_1RE1RB_1LF1RC_1RF1LG_---1LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_15 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_1LE1LB_1RF1LC_1LG1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_1RE1RB_1LF1RC_1RG1LG_---1LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_16 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RE_1LA0LD_1RB0RF_0RB1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LE_1RA0RD_1LB0LF_0LB1LG_0RA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_17 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RE_1LA0LD_1RB0RF_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LE_1RA0RD_1LB0LF_1LA1LG_0RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_18 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RD_0LE0RG_1LA0RF_1LC0RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LD_0RE0LG_1RA0LF_1RC0LA_---1LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_19 : ~halts (TM_from_str "1RB0LC_0RC1RD_0RD1RD_0LE1RG_1LF0RA_1LA0LF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LD_0LD1LD_0RE1LG_1RF0LA_1RA0RF_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_20 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1LC_1LA0RE_0RF0RB_1LG1RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD1RC_1RA0LE_0LF0LB_1RG1LF_---0RD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_21 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD0LF_0LE0RA_1LA0RG_1RA0LD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LE_0LD0RF_0RE0LA_1RA0LG_1LA0RD_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_22 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LA0LD_0RA1RF_1RA---_1RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RA0RD_0LA1LF_1LA---_1LC0LG") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_23 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LA0LD_0RA1RF_1RA---_1RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RA0RD_0LA1LF_1LA---_1LC1RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_24 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RB_1LA1LF_0LA0RF_1RG0LD_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1LB_1RA1RF_0RA0LF_1LG0RD_---1LC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_25 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0RA_0LE1RA_1RB0LF_1LE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0LA_0RE1LA_1LB0RF_1RE0LG_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_26 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0RE_0LE1RA_1RB0LF_1LE0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0LE_0RE1LA_1LB0RF_1RE0LG_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_012_27 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1RF_1LE0LA_0RF1LD_0RA1RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1LF_1RE0RA_0LF1RD_0LA1LF_---0RA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_28 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RD_1RC1RE_0RC1LF_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0LD_1LC1LE_0LC1RF_1RA0RF_0LA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_29 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RE_0LA0LG_0LF0RB_1LC---_0RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0LE_0RA0RG_0RF0LB_1RC---_0LF0RD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_30 : ~halts (TM_from_str "1RB0LC_1LA0LC_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RC_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_31 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB1LG_1LB1RE_0RF---_0LA0RG_0RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB1RG_1RB1LE_0LF---_0RA0LG_0LB0LD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_32 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LE_1RF1RE_0RD0RG_0RA1RD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RE_1LF1LE_0LD0LG_0LA1LD_0LB---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_33 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LE_1RF1RE_0RD0RG_0RA1RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RE_1LF1LE_0LD0LG_0LA1LD_0LC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_34 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LE_1RF1RE_0RD0RG_0RA1RD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RE_1LF1LE_0LD0LG_0LA1LD_1LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_35 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_36 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD0LA_1LB1RE_1LG1RF_1RE---_1RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD0RA_1RB1LE_1RG1LF_1LE---_1LB0LG") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_37 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_38 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RF_1RE0LA_1LA0RD_1RG---_0RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD0LF_1LE0RA_1RA0LD_1LG---_0LA0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_39 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RF_1RE0LA_1LE0RD_1RG---_0RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD0LF_1LE0RA_1RE0LD_1LG---_0LA0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_40 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD1LE_1RA1RF_1RG0LD_0LE---_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD1RE_1LA1LF_1LG0RD_0RE---_1LD0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_41 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD1RE_0LE0RG_1LB1RF_0RA0RD_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD1LE_0RE0LG_1RB1LF_0LA0LD_1RD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_42 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_43 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE1RF_0RF---_1RG1RD_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE1LF_0LF---_1LG1LD_1RG0RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_44 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LB_1RE1RB_0RF0LC_1LG1RF_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RB_1LE1LB_0LF0RC_1RG1LF_---1RC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_45 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LC_1RE---_1RF0RG_1RA0LF_1RC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RC_1LE---_1LF0LG_1LA0RF_1LC1LC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_46 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_0LE---_1RF0LB_0RG1RE_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RE_0RE---_1LF0RB_0LG1LE_0LA1LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_47 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0LB_1RE0LE_1LC0RF_1LA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD0RB_1LE0RE_1RC0LF_1RA1LG_1LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_48 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0RC_1LE0RG_1RF0LA_1RC0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD0LC_1RE0LG_1LF0RA_1LC0LE_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_49 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_0LG1RE_1RA1RF_0LA---_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RD_0RG1LE_1LA1LF_0RA---_1RB0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_50 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_0LB---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_51 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_0LC---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_52 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_1RF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_53 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RF_0RA1RD_0RD0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RF_1LE1LF_0LA1LD_0LD0LG_1LF---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_54 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RF_0RA1RD_0RD1RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RF_1LE1LF_0LA1LD_0LD1LG_1RB---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_55 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LE_1RC0RE_1LA0RF_1RG1RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA1RE_1LC0LE_1RA0LF_1LG1LD_---0LA") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_56 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_1LE1RD_1LF1RB_---0LG_1LC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_1RE1LD_1RF1LB_---0RG_1RC0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_57 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LB_1RF0LE_1LF1RA_1LC1RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RB_1LF0RE_1RF1LA_1RC1LG_---0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_58 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_---1RE_1RF0RA_1LG1RG_1LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_---1LE_1LF0LA_1RG1LG_1RC0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_59 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_1RF1RE_1RB1RA_0RC---_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_1LF1LE_1LB1LA_0LC---_1RE0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_60 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_1RF1RE_1RB1RA_0RC---_1LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_1LF1LE_1LB1LA_0LC---_1RE0LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_61 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_0RE1LA_0RG1RB_1LC0LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_0LE1RA_0LG1LB_1RC0RD_---1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_62 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LD_0LE1RF_1LB0LB_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RD_0RE1LF_1RB0RB_1LA1LG_0RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_63 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE0LG_1RF1RG_1RB0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE0RG_1LF1LG_1LB0RB_0LF---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_64 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1RB_1RF1RG_1RB0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1LB_1LF1LG_1LB0RB_0LF---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_65 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LD_0LE1RF_1LB0LB_1RA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RD_0RE1LF_1RB0RB_1LA1LG_0RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_66 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0LE---_1RF0LB_0RG1RE_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RE_0RE---_1LF0RB_0LG1LE_0LA1LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_67 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_68 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_0RE1LB_1RC1RF_0RB1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_0LE1RB_1LC1LF_0LB1LG_1LB---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_69 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_1RA1LE_0RC0RF_0LC0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RB_1LA1RE_0LC0LF_0RC0LG_1LE---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_70 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_1LA1LC_0RF---_0LA0RG_0RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LA_1RA1RC_0LF---_0RA0LG_0LC0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_71 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_1LA1LC_0RF---_0LA0RG_0RC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LA_1RA1RC_0LF---_0RA0LG_0LC1RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_72 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_1LA1LC_1RF---_1LA1LG_0RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LA_1RA1RC_1LF---_1RA1RG_0LC0LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_73 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LA_1RA0LB_1RF0LB_0RG0RC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RA_1LA0RB_1LF0RB_0LG0LC_0LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_74 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LA_1RA0LB_1RF0LB_0RG0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RA_1LA0RB_1LF0RB_0LG0LC_1LB---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_75 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LA_1RA0LB_1RF1LD_0RG0RC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RA_1LA0RB_1LF1RD_0LG0LC_0LC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_76 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LA_1RA0LB_1RF1LD_0RG0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RA_1LA0RB_1LF1RD_0LG0LC_1LB---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_77 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_0LB0LA_1RF1RG_0RC0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_0RB0RA_1LF1LG_0LC0LF_0LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_78 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC1LG_---1RF_0RF1RA_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC1RG_---1LF_0LF1LA_1RB0RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_79 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA1LG_---1RF_0RF1RA_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA1RG_---1LF_0LF1LA_1RB0RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_80 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LD_1RB0LB_1RF0LG_1RD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RD_1LB0RB_1LF0RG_1LD1LG_0LD---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_012_81 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LD_1RB0LB_1RF1RB_1RD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RD_1LB0RB_1LF1LB_1LD1LG_0LD---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_82 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LA_1RE0LB_1RB---_1RG0LB_0RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RA_1LE0RB_1LB---_1LG0RB_0LE0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_83 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RE_1LE0LC_1LB1RG_0RC0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LE_1RE0RC_1RB1LG_0LC0LF_---0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_84 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RE_1LE0LC_1LB1RG_0RC0RF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LE_1RE0RC_1RB1LG_0LC0LF_---0LD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_012_85 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RG_0LE0LG_0LB1LG_1RA---_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LG_0RE0RG_0RB1RG_1LA---_1LD0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_86 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE1LG_0RE1RA_---1RE_0RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE1RG_0LE1LA_---1LE_0LB0RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_87 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_1RE0LB_0RA1RD_1RG---_1RD1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_1LE0RB_0LA1LD_1LG---_1LD1RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_88 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RC_1RE0LE_1LB1RB_---1RG_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LC_1LE0RE_1RB1LB_---1LG_1LG0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_89 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LF_0RE0RG_1RA1LA_0LC0LD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RF_0LE0LG_1LA1RA_0RC0RD_1LD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_90 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LG_0RE0RC_1RA1LA_0LC---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RG_0LE0LC_1LA1RA_0RC---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_91 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LG_0RE0RC_1RA1LA_0LC---_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RG_0LE0LC_1LA1RA_0RC---_1LE0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_92 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RE_1LE1LD_0RF1RC_---0LG_1LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0LE_1RE1RD_0LF1LC_---0RG_1RB0LB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_93 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0RE_1LE1RB_1RF0LD_---1RC_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0LE_1RE1LB_1LF0RD_---1LC_1LB1RA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_012_94 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0RE_1LE1RB_1RF0LD_---1RC_1RB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0LE_1RE1LB_1LF0RD_---1LC_1LB1RG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_95 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LG_0RE0RC_1RA0RF_0LB---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RG_0LE0LC_1LA0LF_0RB---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_96 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_97 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_0RE0RC_1RA1RF_1RE---_0LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_0LE0LC_1LA1LF_1LE---_0RC0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_98 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_0RE0RC_1RA1RF_1RE---_0RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_0LE0LC_1LA1LF_1LE---_0LB0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_012_99 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD1LG_0RE0RC_1RA1RF_1RE---_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD1RG_0LE0LC_1LA1LF_1LE---_1LB0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
