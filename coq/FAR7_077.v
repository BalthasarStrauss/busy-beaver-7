(* FAR7_077.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 77/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (8%uint63, 21%uint63); (2%uint63, 7%uint63); (10%uint63, 21%uint63); (2%uint63, 9%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (52%uint63, 26%uint63); (54%uint63, 27%uint63); (56%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (38%uint63, 21%uint63); (2%uint63, 45%uint63); (40%uint63, 21%uint63); (2%uint63, 45%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63); (31%uint63, 21%uint63); (2%uint63, 37%uint63); (33%uint63, 21%uint63); (2%uint63, 39%uint63); (33%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 30%uint63); (2%uint63, 61%uint63); (2%uint63, 32%uint63); (2%uint63, 62%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 35%uint63); (2%uint63, 63%uint63); (2%uint63, 36%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 36%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 7%uint63); (3%uint63, 12%uint63); (3%uint63, 14%uint63); (3%uint63, 17%uint63); (9%uint63, 37%uint63); (42%uint63, 18%uint63); (11%uint63, 38%uint63); (3%uint63, 22%uint63); (15%uint63, 39%uint63); (3%uint63, 25%uint63); (59%uint63, 6%uint63); (20%uint63, 41%uint63); (60%uint63, 8%uint63); (3%uint63, 28%uint63); (21%uint63, 43%uint63); (61%uint63, 10%uint63); (46%uint63, 44%uint63); (23%uint63, 45%uint63); (3%uint63, 29%uint63); (3%uint63, 30%uint63); (62%uint63, 13%uint63); (3%uint63, 34%uint63); (27%uint63, 54%uint63); (62%uint63, 16%uint63); (27%uint63, 54%uint63); (3%uint63, 34%uint63); (62%uint63, 19%uint63); (62%uint63, 24%uint63); (62%uint63, 26%uint63); (50%uint63, 47%uint63); (51%uint63, 48%uint63); (52%uint63, 49%uint63); (62%uint63, 26%uint63); (53%uint63, 55%uint63); (56%uint63, 57%uint63); (42%uint63, 31%uint63); (42%uint63, 32%uint63); (42%uint63, 33%uint63); (56%uint63, 57%uint63); (42%uint63, 35%uint63); (3%uint63, 58%uint63); (42%uint63, 36%uint63); (46%uint63, 44%uint63); (42%uint63, 40%uint63); (3%uint63, 58%uint63); (46%uint63, 44%uint63); (46%uint63, 44%uint63); (46%uint63, 44%uint63); (3%uint63, 58%uint63); (3%uint63, 58%uint63); (3%uint63, 58%uint63); (3%uint63, 58%uint63); (42%uint63, 40%uint63); (46%uint63, 44%uint63); (3%uint63, 58%uint63); (46%uint63, 44%uint63); (61%uint63, 10%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (23%uint63, 45%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (51%uint63, 24%uint63); (53%uint63, 25%uint63); (54%uint63, 26%uint63); (55%uint63, 27%uint63); (56%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (39%uint63, 21%uint63); (2%uint63, 45%uint63); (41%uint63, 21%uint63); (2%uint63, 45%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 37%uint63); (33%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 30%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 61%uint63); (2%uint63, 36%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 36%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (22%uint63, 11%uint63); (9%uint63, 12%uint63); (4%uint63, 3%uint63); (4%uint63, 6%uint63); (10%uint63, 13%uint63); (54%uint63, 20%uint63); (55%uint63, 21%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (24%uint63, 11%uint63); (22%uint63, 14%uint63); (22%uint63, 15%uint63); (25%uint63, 11%uint63); (26%uint63, 11%uint63); (60%uint63, 38%uint63); (62%uint63, 39%uint63); (63%uint63, 40%uint63); (63%uint63, 42%uint63); (22%uint63, 32%uint63); (22%uint63, 36%uint63); (4%uint63, 28%uint63); (4%uint63, 16%uint63); (4%uint63, 31%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 17%uint63); (23%uint63, 13%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (27%uint63, 13%uint63); (41%uint63, 11%uint63); (29%uint63, 13%uint63); (30%uint63, 13%uint63); (4%uint63, 44%uint63); (43%uint63, 11%uint63); (4%uint63, 44%uint63); (22%uint63, 47%uint63); (22%uint63, 48%uint63); (22%uint63, 49%uint63); (4%uint63, 45%uint63); (22%uint63, 49%uint63); (4%uint63, 46%uint63); (63%uint63, 42%uint63); (35%uint63, 13%uint63); (37%uint63, 13%uint63); (50%uint63, 11%uint63); (51%uint63, 11%uint63); (51%uint63, 11%uint63); (4%uint63, 52%uint63); (4%uint63, 52%uint63); (37%uint63, 13%uint63); (63%uint63, 42%uint63); (4%uint63, 8%uint63); (4%uint63, 8%uint63); (26%uint63, 11%uint63); (26%uint63, 11%uint63); (26%uint63, 11%uint63); (26%uint63, 11%uint63); (4%uint63, 8%uint63); (26%uint63, 11%uint63); (4%uint63, 8%uint63); (4%uint63, 8%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (10%uint63, 5%uint63); (6%uint63, 35%uint63); (9%uint63, 35%uint63); (11%uint63, 35%uint63); (7%uint63, 49%uint63); (33%uint63, 8%uint63); (12%uint63, 35%uint63); (13%uint63, 51%uint63); (31%uint63, 57%uint63); (16%uint63, 53%uint63); (17%uint63, 54%uint63); (36%uint63, 14%uint63); (15%uint63, 35%uint63); (22%uint63, 54%uint63); (39%uint63, 18%uint63); (40%uint63, 19%uint63); (20%uint63, 35%uint63); (21%uint63, 35%uint63); (27%uint63, 54%uint63); (28%uint63, 54%uint63); (43%uint63, 23%uint63); (24%uint63, 35%uint63); (30%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 35%uint63); (50%uint63, 25%uint63); (52%uint63, 26%uint63); (30%uint63, 54%uint63); (52%uint63, 26%uint63); (31%uint63, 58%uint63); (31%uint63, 59%uint63); (32%uint63, 57%uint63); (31%uint63, 59%uint63); (46%uint63, 45%uint63); (34%uint63, 57%uint63); (31%uint63, 59%uint63); (31%uint63, 59%uint63); (37%uint63, 57%uint63); (38%uint63, 57%uint63); (33%uint63, 47%uint63); (31%uint63, 59%uint63); (42%uint63, 57%uint63); (31%uint63, 59%uint63); (46%uint63, 48%uint63); (41%uint63, 49%uint63); (12%uint63, 35%uint63); (46%uint63, 55%uint63); (9%uint63, 35%uint63); (44%uint63, 57%uint63); (9%uint63, 35%uint63); (44%uint63, 57%uint63); (9%uint63, 35%uint63); (9%uint63, 35%uint63); (46%uint63, 56%uint63); (46%uint63, 60%uint63); (11%uint63, 35%uint63); (11%uint63, 35%uint63); (11%uint63, 35%uint63); (46%uint63, 61%uint63); (46%uint63, 62%uint63); (46%uint63, 63%uint63); (46%uint63, 63%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (17%uint63, 3%uint63); (36%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (28%uint63, 11%uint63); (30%uint63, 12%uint63); (36%uint63, 27%uint63); (57%uint63, 13%uint63); (58%uint63, 14%uint63); (36%uint63, 15%uint63); (36%uint63, 16%uint63); (36%uint63, 18%uint63); (36%uint63, 19%uint63); (6%uint63, 24%uint63); (36%uint63, 34%uint63); (36%uint63, 35%uint63); (47%uint63, 22%uint63); (48%uint63, 23%uint63); (58%uint63, 25%uint63); (58%uint63, 26%uint63); (30%uint63, 51%uint63); (36%uint63, 32%uint63); (36%uint63, 33%uint63); (36%uint63, 44%uint63); (6%uint63, 20%uint63); (36%uint63, 42%uint63); (6%uint63, 21%uint63); (36%uint63, 43%uint63); (36%uint63, 29%uint63); (36%uint63, 31%uint63); (36%uint63, 27%uint63); (36%uint63, 27%uint63); (6%uint63, 37%uint63); (30%uint63, 55%uint63); (48%uint63, 40%uint63); (48%uint63, 41%uint63); (58%uint63, 45%uint63); (58%uint63, 46%uint63); (36%uint63, 27%uint63); (36%uint63, 27%uint63); (36%uint63, 44%uint63); (36%uint63, 49%uint63); (36%uint63, 50%uint63); (6%uint63, 38%uint63); (6%uint63, 39%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63); (58%uint63, 56%uint63); (48%uint63, 62%uint63); (48%uint63, 62%uint63); (36%uint63, 43%uint63); (58%uint63, 59%uint63); (36%uint63, 16%uint63); (6%uint63, 24%uint63); (6%uint63, 24%uint63); (36%uint63, 16%uint63); (36%uint63, 33%uint63); (36%uint63, 33%uint63); (58%uint63, 46%uint63); (30%uint63, 55%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 30%uint63); (20%uint63, 31%uint63); (21%uint63, 32%uint63); (22%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (29%uint63, 37%uint63); (29%uint63, 37%uint63); (11%uint63, 14%uint63); (11%uint63, 15%uint63); (11%uint63, 16%uint63); (12%uint63, 3%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 10%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 25%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (38%uint63, 39%uint63); (11%uint63, 53%uint63); (40%uint63, 41%uint63); (11%uint63, 58%uint63); (42%uint63, 45%uint63); (11%uint63, 59%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (43%uint63, 46%uint63); (44%uint63, 48%uint63); (11%uint63, 63%uint63); (47%uint63, 50%uint63); (11%uint63, 63%uint63); (49%uint63, 51%uint63); (49%uint63, 51%uint63); (22%uint63, 33%uint63); (12%uint63, 52%uint63); (22%uint63, 33%uint63); (22%uint63, 33%uint63); (22%uint63, 33%uint63); (22%uint63, 33%uint63); (12%uint63, 54%uint63); (12%uint63, 55%uint63); (28%uint63, 36%uint63); (12%uint63, 56%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (32%uint63, 21%uint63); (61%uint63, 22%uint63); (61%uint63, 27%uint63); (61%uint63, 37%uint63); (61%uint63, 39%uint63); (61%uint63, 40%uint63); (61%uint63, 42%uint63); (61%uint63, 44%uint63); (61%uint63, 47%uint63); (61%uint63, 47%uint63); (55%uint63, 23%uint63); (60%uint63, 30%uint63); (54%uint63, 33%uint63); (19%uint63, 31%uint63); (15%uint63, 28%uint63); (17%uint63, 29%uint63); (60%uint63, 36%uint63); (16%uint63, 26%uint63); (18%uint63, 24%uint63); (54%uint63, 51%uint63); (20%uint63, 10%uint63); (63%uint63, 21%uint63); (14%uint63, 25%uint63); (15%uint63, 45%uint63); (15%uint63, 46%uint63); (54%uint63, 59%uint63); (60%uint63, 36%uint63); (18%uint63, 41%uint63); (60%uint63, 36%uint63); (60%uint63, 36%uint63); (19%uint63, 31%uint63); (60%uint63, 36%uint63); (18%uint63, 41%uint63); (60%uint63, 36%uint63); (16%uint63, 50%uint63); (16%uint63, 53%uint63); (60%uint63, 36%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (17%uint63, 38%uint63); (14%uint63, 34%uint63); (15%uint63, 46%uint63); (17%uint63, 43%uint63); (61%uint63, 27%uint63); (61%uint63, 22%uint63); (17%uint63, 29%uint63); (17%uint63, 29%uint63); (17%uint63, 29%uint63); (14%uint63, 35%uint63); (61%uint63, 22%uint63); (63%uint63, 21%uint63); (19%uint63, 31%uint63); (63%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 4%uint63); (12%uint63, 5%uint63); (14%uint63, 6%uint63); (15%uint63, 7%uint63); (40%uint63, 13%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (8%uint63, 20%uint63); (8%uint63, 23%uint63); (8%uint63, 25%uint63); (40%uint63, 21%uint63); (8%uint63, 27%uint63); (8%uint63, 29%uint63); (9%uint63, 18%uint63); (9%uint63, 19%uint63); (10%uint63, 31%uint63); (10%uint63, 32%uint63); (9%uint63, 22%uint63); (40%uint63, 59%uint63); (10%uint63, 36%uint63); (9%uint63, 24%uint63); (10%uint63, 37%uint63); (9%uint63, 26%uint63); (10%uint63, 39%uint63); (9%uint63, 28%uint63); (10%uint63, 43%uint63); (9%uint63, 30%uint63); (10%uint63, 47%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (57%uint63, 50%uint63); (58%uint63, 51%uint63); (62%uint63, 54%uint63); (11%uint63, 49%uint63); (11%uint63, 53%uint63); (62%uint63, 54%uint63); (11%uint63, 55%uint63); (8%uint63, 56%uint63); (14%uint63, 33%uint63); (14%uint63, 34%uint63); (11%uint63, 61%uint63); (14%uint63, 35%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (11%uint63, 61%uint63); (14%uint63, 38%uint63); (12%uint63, 44%uint63); (40%uint63, 13%uint63); (40%uint63, 13%uint63); (14%uint63, 38%uint63); (12%uint63, 48%uint63); (40%uint63, 13%uint63); (12%uint63, 52%uint63); (9%uint63, 60%uint63); (8%uint63, 29%uint63); (8%uint63, 29%uint63); (40%uint63, 59%uint63); (10%uint63, 47%uint63); (12%uint63, 52%uint63); (8%uint63, 29%uint63); (40%uint63, 59%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (9%uint63, 3%uint63); (11%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 8%uint63); (14%uint63, 12%uint63); (17%uint63, 15%uint63); (19%uint63, 18%uint63); (4%uint63, 10%uint63); (29%uint63, 23%uint63); (4%uint63, 13%uint63); (33%uint63, 16%uint63); (36%uint63, 30%uint63); (4%uint63, 20%uint63); (9%uint63, 21%uint63); (41%uint63, 22%uint63); (4%uint63, 37%uint63); (9%uint63, 25%uint63); (4%uint63, 38%uint63); (42%uint63, 43%uint63); (11%uint63, 24%uint63); (49%uint63, 28%uint63); (9%uint63, 27%uint63); (32%uint63, 56%uint63); (11%uint63, 26%uint63); (40%uint63, 58%uint63); (11%uint63, 31%uint63); (49%uint63, 35%uint63); (4%uint63, 38%uint63); (9%uint63, 39%uint63); (48%uint63, 61%uint63); (4%uint63, 44%uint63); (4%uint63, 34%uint63); (42%uint63, 52%uint63); (49%uint63, 47%uint63); (4%uint63, 38%uint63); (50%uint63, 18%uint63); (51%uint63, 18%uint63); (11%uint63, 46%uint63); (4%uint63, 53%uint63); (4%uint63, 45%uint63); (4%uint63, 38%uint63); (9%uint63, 54%uint63); (42%uint63, 43%uint63); (42%uint63, 52%uint63); (48%uint63, 61%uint63); (49%uint63, 47%uint63); (4%uint63, 53%uint63); (4%uint63, 55%uint63); (4%uint63, 38%uint63); (4%uint63, 38%uint63); (9%uint63, 54%uint63); (42%uint63, 43%uint63); (11%uint63, 62%uint63); (42%uint63, 52%uint63); (33%uint63, 16%uint63); (36%uint63, 30%uint63); (33%uint63, 16%uint63); (29%uint63, 23%uint63); (36%uint63, 30%uint63); (33%uint63, 16%uint63); (48%uint63, 61%uint63); (36%uint63, 30%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (12%uint63, 8%uint63); (5%uint63, 13%uint63); (22%uint63, 10%uint63); (26%uint63, 11%uint63); (14%uint63, 34%uint63); (15%uint63, 36%uint63); (4%uint63, 6%uint63); (16%uint63, 37%uint63); (4%uint63, 7%uint63); (4%uint63, 9%uint63); (41%uint63, 8%uint63); (17%uint63, 32%uint63); (26%uint63, 21%uint63); (26%uint63, 23%uint63); (26%uint63, 24%uint63); (27%uint63, 29%uint63); (46%uint63, 59%uint63); (48%uint63, 61%uint63); (49%uint63, 63%uint63); (4%uint63, 18%uint63); (45%uint63, 8%uint63); (4%uint63, 19%uint63); (4%uint63, 20%uint63); (30%uint63, 37%uint63); (52%uint63, 8%uint63); (53%uint63, 8%uint63); (57%uint63, 63%uint63); (4%uint63, 25%uint63); (26%uint63, 33%uint63); (40%uint63, 39%uint63); (31%uint63, 47%uint63); (4%uint63, 28%uint63); (56%uint63, 32%uint63); (38%uint63, 37%uint63); (60%uint63, 32%uint63); (62%uint63, 32%uint63); (26%uint63, 43%uint63); (4%uint63, 35%uint63); (53%uint63, 8%uint63); (41%uint63, 8%uint63); (57%uint63, 63%uint63); (4%uint63, 42%uint63); (55%uint63, 54%uint63); (41%uint63, 8%uint63); (26%uint63, 24%uint63); (44%uint63, 47%uint63); (26%uint63, 24%uint63); (26%uint63, 24%uint63); (51%uint63, 37%uint63); (26%uint63, 58%uint63); (41%uint63, 8%uint63); (41%uint63, 8%uint63); (4%uint63, 50%uint63); (53%uint63, 8%uint63); (27%uint63, 29%uint63); (26%uint63, 24%uint63); (4%uint63, 42%uint63); (62%uint63, 32%uint63); (27%uint63, 29%uint63); (62%uint63, 32%uint63); (27%uint63, 29%uint63); (62%uint63, 32%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (9%uint63, 3%uint63); (13%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (11%uint63, 40%uint63); (12%uint63, 42%uint63); (19%uint63, 10%uint63); (4%uint63, 14%uint63); (20%uint63, 10%uint63); (4%uint63, 38%uint63); (4%uint63, 39%uint63); (4%uint63, 15%uint63); (18%uint63, 42%uint63); (21%uint63, 42%uint63); (26%uint63, 10%uint63); (27%uint63, 10%uint63); (4%uint63, 48%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 49%uint63); (29%uint63, 10%uint63); (30%uint63, 10%uint63); (31%uint63, 42%uint63); (32%uint63, 42%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (30%uint63, 10%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (4%uint63, 61%uint63); (4%uint63, 63%uint63); (35%uint63, 42%uint63); (37%uint63, 42%uint63); (4%uint63, 63%uint63); (37%uint63, 42%uint63); (4%uint63, 63%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (9%uint63, 41%uint63); (13%uint63, 46%uint63); (9%uint63, 43%uint63); (13%uint63, 47%uint63); (9%uint63, 50%uint63); (9%uint63, 51%uint63); (19%uint63, 16%uint63); (19%uint63, 17%uint63); (12%uint63, 54%uint63); (12%uint63, 55%uint63); (13%uint63, 52%uint63); (13%uint63, 53%uint63); (19%uint63, 22%uint63); (19%uint63, 23%uint63); (9%uint63, 60%uint63); (9%uint63, 62%uint63); (19%uint63, 28%uint63); (9%uint63, 62%uint63); (9%uint63, 62%uint63); (19%uint63, 28%uint63); (13%uint63, 56%uint63); (12%uint63, 57%uint63); (13%uint63, 59%uint63); (12%uint63, 58%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (53%uint63, 22%uint63); (54%uint63, 23%uint63); (55%uint63, 24%uint63); (56%uint63, 25%uint63); (57%uint63, 26%uint63); (58%uint63, 27%uint63); (59%uint63, 28%uint63); (60%uint63, 29%uint63); (60%uint63, 29%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 39%uint63); (2%uint63, 39%uint63); (19%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 34%uint63); (38%uint63, 21%uint63); (2%uint63, 34%uint63); (38%uint63, 21%uint63); (2%uint63, 61%uint63); (40%uint63, 21%uint63); (2%uint63, 62%uint63); (42%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (2%uint63, 41%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_077_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RA_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LA_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RB_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LB_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RC_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LC_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RG_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LG_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LC0LD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RC0RD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LC0RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RC0LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LA_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RA_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_077_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RC_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LC_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LB_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RB_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LB_1RF1LE_0RC0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RB_1LF1RE_0LC0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_18 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LB_1RF1LE_1RC0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RB_1LF1RE_1LC0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_19 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_20 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_21 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RA_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LA_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_23 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RB_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LB_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_25 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RE_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LE_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_26 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RF_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LF_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_27 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RG_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LG_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_28 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RB_1RE0LD_1LB1LF_0RB0RA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LB_1LE0RD_1RB1RF_0LB0LA_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_29 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0LA_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0RA_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_30 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0LD_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0RD_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_31 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0LE_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0RE_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_32 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RD_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LD_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_33 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RE_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LE_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_34 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RF_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LF_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_35 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LB_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RB_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_36 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LB_0RA0RE_1RD1LF_0RC0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RB_0LA0LE_1LD1RF_0LC0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_37 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LB_0RA0RE_1RD1LF_1RC0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RB_0LA0LE_1LD1RF_1LC0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_38 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LD_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RD_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_39 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LE_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RE_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_40 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LF_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RF_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_41 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_42 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RB_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LB_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_43 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RC_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LC_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_44 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RD_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LD_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_45 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RE_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LE_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_46 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RF_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LF_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_47 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RG_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LG_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_48 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RG_1LB0LB_0LD0LF_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LG_1RB0RB_0RD0RF_1RE0LG_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_49 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LB_1LE0RA_0LF0LD_1RG0LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1RB_1RE0LA_0RF0RD_1LG0RE_1LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_50 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LC1LD_0LF0LE_0RA0RF_1RE1LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RC1RD_0RF0RE_0LA0LF_1LE1RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_51 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RB_0RB0LE_1LF0LE_1RA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LB_0LB0RE_1RF0RE_1LA0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_52 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RB_1LE0LF_0LF0LB_1LB1LE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD1LB_1RE0RF_0RF0RB_1RB1RE_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_53 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_0RF0LE_1LC0LB_---1LA_1RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RE_0LF0RE_1RC0RB_---1RA_1LF1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_54 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_0RF0LE_1LC0LB_---1LA_1RG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RE_0LF0RE_1RC0RB_---1RA_1LG1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_55 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_1RF0LE_1LC0LB_---0RA_1RG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RE_1LF0RE_1RC0RB_---0LA_1LG1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_56 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0RA_0LF1LC_1LC0LD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RE_1RC0LA_0RF1RC_1RC0RD_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_57 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0RF_1LE0LE_1LB0LC_0RA1LB_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_0RD0LF_1RE0RE_1RB0RC_0LA1RB_1RE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_58 : ~halts (TM_from_str "1RB1RG_1RC0RB_0RD1RD_1RE0LF_1LF0RA_1RC0LA_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_0LD1LD_1LE0RF_1RF0LA_1LC0RA_0RD---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_59 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LE_0RA0LE_1RG1LF_0LC1LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0RE_0LA0RE_1LG1RF_0RC1RB_0LD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_60 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_0LE0LC_1LF0LE_1RB0RE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LA_0RE0RC_1RF0RE_1LB0LE_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_61 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_1LF0LC_1RB1RA_0LA0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LE_1RF0RC_1LB1LA_0RA0RD_0RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_62 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RE_1LE0LC_0LF0LE_0LA0RA_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD1LE_1RE0RC_0RF0RE_0RA0LA_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_63 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LG_0RD0LE_1RF0LC_1RA---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RG_0LD0RE_1LF0RC_1LA---_0LA0LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_64 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RA_0LD0LE_---1LF_0LA0RG_1LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LA_0RD0RE_---1RF_0RA0LG_1RE1RC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_65 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1LA_1LE1RA_0LB0LF_1LC1LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD1RA_1RE1LA_0RB0RF_1RC1RE_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_66 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0LF0LE_0LC0RE_1RG0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LA_0RF0RE_0RC0LE_1LG0RE_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_67 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0LF0LE_0LC1LD_1RG0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LA_0RF0RE_0RC1RD_1LG0RE_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_68 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RE_1LG0LE_0LD0RF_0LC---_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LE_1RG0RE_0RD0LF_0RC---_1LA0LG") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_69 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD0LF_1RE0LA_1LF0RA_0LC0LE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD0RF_1LE0RA_1RF0LA_0RC0RE_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_70 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD0RC_1LE1LB_0RA0LF_0LE1LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD0LC_1RE1RB_0LA0RF_0RE1RD_---1LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_71 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LE_0LF0LC_0LF0RA_1RA1LC_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RE_0RF0RC_0RF0LA_1LA1RC_1RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_72 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RA_1LE0RC_1RB0LF_0RD0LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LA_1RE0LC_1LB0RF_0LD0RE_1LF---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_73 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RE_1LC---_1LG0LF_1RA1LE_1LF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LE_1RC---_1RG0RF_1LA1RE_1RF0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_74 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RB_0LE0LF_0LF0LC_1RA1LD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_0LD0LB_0RE0RF_0RF0RC_1LA1RD_1RB---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_75 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RC_1LE1LB_0LF0LE_1RA1LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_0LD0LC_1RE1RB_0RF0RE_1LA1RD_---1LD") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_76 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LE_1RA0LC_1RE0LB_0RD---_1LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RE_1LA0RC_1LE0RB_0LD---_1RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_77 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RB_0LF0LE_0LA1LD_1LE0RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LB_0RF0RE_0RA1RD_1RE0LA_0LD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_78 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1RF_0LE---_1RA1LF_1LG0LE_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1LF_0RE---_1LA1RF_1RG0RE_1RE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_79 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1RF_1LE---_1RA1LF_1LG0LE_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1LF_1RE---_1LA1RF_1RG0RE_1RE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_80 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RG_1LE---_0LC0LF_1LG0RD_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LG_1RE---_0RC0RF_1RG0LD_1LA0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_81 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD0RB_1LE0LC_1RF0LD_---0RA_0RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD0LB_1RE0RC_1LF0RD_---0LA_0LE0RF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_82 : ~halts (TM_from_str "1RB1RG_1RC1LC_0LD0RF_0LA1LE_1LB0LB_---1RA_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RC_0RD0LF_0RA1RE_1RB0RB_---1LA_1RD0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_83 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RF_0LE0LD_1LB0RB_1RA0RB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LF_0RE0RD_1RB0LB_1LA0LB_---0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_077_84 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RF_0LE0LD_1LB0RB_1RA0RB_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LF_0RE0RD_1RB0LB_1LA0LB_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_85 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0LG_1RE1LB_0RE0RF_---1LG_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0RG_1LE1RB_0LE0LF_---1RG_1LA0RD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_077_86 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0LG_1RE1LB_0RE1RF_---1RG_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0RG_1LE1RB_0LE1LF_---1LG_1LA0RD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_87 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1RE1RC_1LB1RA_0LA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1LE1LC_1RB1LA_0RA0RB_0LC---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_88 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0RE_1LE0RB_0LF0LE_1RA0LD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0LE_1RE0LB_0RF0RE_1LA0RD_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_077_89 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD1RB_1RE0LE_1LD1LC_0RA0LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD1LB_1LE0RE_1RD1RC_0LA0RA_0LB---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_90 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_91 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_92 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_93 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_94 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_95 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_96 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_97 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_1RF1LE_0LC1LC_---0RD_0RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LA_1LF1RE_0RC1RC_---0LD_0LF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_98 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_1RF1LE_0LC1LC_---0RD_1LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LA_1LF1RE_0RC1RC_---0LD_1RE0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_077_99 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RB_0RC1LE_1LF0LE_1RA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LD_1RB0LB_0LC1RE_1RF0RE_1LA0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
