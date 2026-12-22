(* FAR7_074.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 74/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 3%uint63); (4%uint63, 5%uint63); (15%uint63, 12%uint63); (9%uint63, 7%uint63); (31%uint63, 6%uint63); (26%uint63, 13%uint63); (31%uint63, 8%uint63); (41%uint63, 18%uint63); (24%uint63, 21%uint63); (17%uint63, 19%uint63); (10%uint63, 22%uint63); (60%uint63, 53%uint63); (60%uint63, 53%uint63); (52%uint63, 27%uint63); (16%uint63, 33%uint63); (34%uint63, 42%uint63); (30%uint63, 21%uint63); (60%uint63, 53%uint63); (31%uint63, 32%uint63); (52%uint63, 35%uint63); (31%uint63, 14%uint63); (44%uint63, 25%uint63); (52%uint63, 36%uint63); (24%uint63, 38%uint63); (26%uint63, 13%uint63); (28%uint63, 33%uint63); (60%uint63, 53%uint63); (51%uint63, 49%uint63); (47%uint63, 46%uint63); (24%uint63, 39%uint63); (29%uint63, 22%uint63); (41%uint63, 18%uint63); (62%uint63, 37%uint63); (54%uint63, 21%uint63); (60%uint63, 53%uint63); (60%uint63, 53%uint63); (26%uint63, 13%uint63); (31%uint63, 20%uint63); (31%uint63, 23%uint63); (47%uint63, 46%uint63); (43%uint63, 33%uint63); (31%uint63, 32%uint63); (51%uint63, 49%uint63); (40%uint63, 22%uint63); (52%uint63, 36%uint63); (31%uint63, 32%uint63); (30%uint63, 21%uint63); (52%uint63, 36%uint63); (31%uint63, 32%uint63); (47%uint63, 46%uint63); (54%uint63, 21%uint63); (55%uint63, 33%uint63); (60%uint63, 53%uint63); (24%uint63, 39%uint63); (51%uint63, 49%uint63); (26%uint63, 13%uint63); (26%uint63, 13%uint63); (62%uint63, 56%uint63); (62%uint63, 57%uint63); (16%uint63, 58%uint63); (26%uint63, 13%uint63); (50%uint63, 22%uint63); (62%uint63, 61%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (47%uint63, 24%uint63); (49%uint63, 25%uint63); (52%uint63, 26%uint63); (55%uint63, 27%uint63); (56%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (59%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 50%uint63); (63%uint63, 21%uint63); (2%uint63, 50%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63); (2%uint63, 30%uint63); (2%uint63, 39%uint63); (2%uint63, 31%uint63); (2%uint63, 40%uint63); (19%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 41%uint63); (2%uint63, 33%uint63); (2%uint63, 35%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 35%uint63); (2%uint63, 43%uint63); (2%uint63, 60%uint63); (34%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 60%uint63); (2%uint63, 60%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (28%uint63, 3%uint63); (6%uint63, 15%uint63); (33%uint63, 5%uint63); (8%uint63, 16%uint63); (35%uint63, 7%uint63); (10%uint63, 26%uint63); (39%uint63, 9%uint63); (12%uint63, 34%uint63); (45%uint63, 11%uint63); (17%uint63, 36%uint63); (50%uint63, 13%uint63); (19%uint63, 37%uint63); (21%uint63, 14%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (54%uint63, 18%uint63); (24%uint63, 44%uint63); (57%uint63, 20%uint63); (27%uint63, 52%uint63); (33%uint63, 29%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (61%uint63, 25%uint63); (27%uint63, 52%uint63); (32%uint63, 14%uint63); (61%uint63, 25%uint63); (28%uint63, 43%uint63); (8%uint63, 56%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (33%uint63, 38%uint63); (28%uint63, 48%uint63); (40%uint63, 14%uint63); (28%uint63, 53%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (8%uint63, 59%uint63); (28%uint63, 55%uint63); (33%uint63, 46%uint63); (33%uint63, 49%uint63); (33%uint63, 51%uint63); (63%uint63, 15%uint63); (47%uint63, 14%uint63); (28%uint63, 62%uint63); (8%uint63, 59%uint63); (33%uint63, 51%uint63); (63%uint63, 15%uint63); (8%uint63, 59%uint63); (28%uint63, 62%uint63); (8%uint63, 59%uint63); (47%uint63, 14%uint63); (63%uint63, 15%uint63); (28%uint63, 62%uint63); (63%uint63, 15%uint63); (23%uint63, 14%uint63); (28%uint63, 62%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (10%uint63, 26%uint63); (28%uint63, 62%uint63); (63%uint63, 15%uint63); (35%uint63, 60%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 3%uint63); (22%uint63, 21%uint63); (13%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 6%uint63); (16%uint63, 7%uint63); (17%uint63, 8%uint63); (18%uint63, 9%uint63); (19%uint63, 10%uint63); (20%uint63, 11%uint63); (20%uint63, 11%uint63); (23%uint63, 32%uint63); (24%uint63, 38%uint63); (25%uint63, 40%uint63); (26%uint63, 42%uint63); (27%uint63, 43%uint63); (28%uint63, 44%uint63); (29%uint63, 45%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (47%uint63, 49%uint63); (54%uint63, 31%uint63); (54%uint63, 33%uint63); (54%uint63, 34%uint63); (54%uint63, 35%uint63); (54%uint63, 36%uint63); (54%uint63, 37%uint63); (54%uint63, 39%uint63); (54%uint63, 41%uint63); (54%uint63, 41%uint63); (48%uint63, 56%uint63); (47%uint63, 49%uint63); (55%uint63, 56%uint63); (60%uint63, 56%uint63); (60%uint63, 56%uint63); (60%uint63, 56%uint63); (60%uint63, 56%uint63); (47%uint63, 49%uint63); (60%uint63, 56%uint63); (47%uint63, 49%uint63); (60%uint63, 56%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (52%uint63, 50%uint63); (53%uint63, 51%uint63); (13%uint63, 61%uint63); (47%uint63, 49%uint63); (47%uint63, 49%uint63); (54%uint63, 33%uint63); (54%uint63, 33%uint63); (54%uint63, 63%uint63); (59%uint63, 58%uint63); (13%uint63, 61%uint63); (15%uint63, 62%uint63); (47%uint63, 49%uint63); (54%uint63, 33%uint63); (59%uint63, 58%uint63); (14%uint63, 57%uint63); (16%uint63, 7%uint63); (48%uint63, 56%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (29%uint63, 7%uint63); (14%uint63, 5%uint63); (31%uint63, 39%uint63); (15%uint63, 6%uint63); (16%uint63, 8%uint63); (45%uint63, 55%uint63); (17%uint63, 9%uint63); (18%uint63, 10%uint63); (19%uint63, 11%uint63); (20%uint63, 12%uint63); (21%uint63, 13%uint63); (21%uint63, 13%uint63); (32%uint63, 40%uint63); (33%uint63, 41%uint63); (34%uint63, 42%uint63); (35%uint63, 43%uint63); (36%uint63, 44%uint63); (37%uint63, 46%uint63); (38%uint63, 48%uint63); (38%uint63, 48%uint63); (47%uint63, 56%uint63); (49%uint63, 57%uint63); (50%uint63, 58%uint63); (51%uint63, 59%uint63); (52%uint63, 60%uint63); (53%uint63, 61%uint63); (54%uint63, 62%uint63); (29%uint63, 22%uint63); (54%uint63, 62%uint63); (29%uint63, 23%uint63); (29%uint63, 24%uint63); (29%uint63, 25%uint63); (29%uint63, 26%uint63); (29%uint63, 27%uint63); (29%uint63, 28%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (45%uint63, 55%uint63); (45%uint63, 55%uint63); (45%uint63, 55%uint63); (45%uint63, 55%uint63); (45%uint63, 55%uint63); (45%uint63, 55%uint63); (63%uint63, 39%uint63); (45%uint63, 55%uint63); (63%uint63, 39%uint63); (45%uint63, 55%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (14%uint63, 5%uint63); (29%uint63, 23%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 30%uint63); (12%uint63, 3%uint63); (13%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 6%uint63); (16%uint63, 7%uint63); (17%uint63, 8%uint63); (18%uint63, 9%uint63); (19%uint63, 10%uint63); (20%uint63, 11%uint63); (20%uint63, 11%uint63); (22%uint63, 39%uint63); (23%uint63, 40%uint63); (24%uint63, 41%uint63); (25%uint63, 42%uint63); (26%uint63, 43%uint63); (27%uint63, 44%uint63); (28%uint63, 45%uint63); (29%uint63, 46%uint63); (29%uint63, 46%uint63); (47%uint63, 31%uint63); (60%uint63, 32%uint63); (60%uint63, 33%uint63); (60%uint63, 34%uint63); (60%uint63, 35%uint63); (60%uint63, 36%uint63); (60%uint63, 37%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (48%uint63, 50%uint63); (49%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (53%uint63, 58%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (54%uint63, 31%uint63); (51%uint63, 56%uint63); (52%uint63, 57%uint63); (59%uint63, 4%uint63); (62%uint63, 32%uint63); (63%uint63, 32%uint63); (52%uint63, 57%uint63); (54%uint63, 31%uint63); (17%uint63, 8%uint63); (48%uint63, 50%uint63); (48%uint63, 50%uint63); (59%uint63, 4%uint63); (23%uint63, 40%uint63); (54%uint63, 31%uint63); (17%uint63, 8%uint63); (54%uint63, 31%uint63); (54%uint63, 31%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (51%uint63, 22%uint63); (52%uint63, 23%uint63); (59%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (45%uint63, 21%uint63); (4%uint63, 53%uint63); (48%uint63, 21%uint63); (4%uint63, 53%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (38%uint63, 21%uint63); (4%uint63, 44%uint63); (40%uint63, 21%uint63); (40%uint63, 21%uint63); (4%uint63, 46%uint63); (4%uint63, 47%uint63); (4%uint63, 47%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (17%uint63, 21%uint63); (4%uint63, 37%uint63); (4%uint63, 39%uint63); (4%uint63, 41%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 32%uint63); (4%uint63, 43%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (35%uint63, 25%uint63); (40%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 47%uint63); (2%uint63, 61%uint63); (2%uint63, 48%uint63); (2%uint63, 62%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 52%uint63); (46%uint63, 21%uint63); (2%uint63, 54%uint63); (46%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (32%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (38%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (62%uint63, 31%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 37%uint63); (61%uint63, 23%uint63); (53%uint63, 25%uint63); (61%uint63, 23%uint63); (61%uint63, 23%uint63); (61%uint63, 23%uint63); (54%uint63, 25%uint63); (55%uint63, 25%uint63); (56%uint63, 25%uint63); (56%uint63, 25%uint63); (61%uint63, 23%uint63); (61%uint63, 23%uint63); (61%uint63, 23%uint63); (20%uint63, 29%uint63); (11%uint63, 50%uint63); (11%uint63, 50%uint63); (11%uint63, 57%uint63); (11%uint63, 58%uint63); (11%uint63, 59%uint63); (11%uint63, 59%uint63); (51%uint63, 27%uint63); (52%uint63, 27%uint63); (52%uint63, 27%uint63); (11%uint63, 38%uint63); (11%uint63, 39%uint63); (11%uint63, 40%uint63); (11%uint63, 41%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 47%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (51%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 42%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (20%uint63, 21%uint63); (2%uint63, 46%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (9%uint63, 8%uint63); (5%uint63, 39%uint63); (10%uint63, 59%uint63); (11%uint63, 59%uint63); (7%uint63, 46%uint63); (12%uint63, 59%uint63); (4%uint63, 6%uint63); (9%uint63, 13%uint63); (9%uint63, 14%uint63); (9%uint63, 15%uint63); (9%uint63, 23%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (4%uint63, 18%uint63); (19%uint63, 46%uint63); (20%uint63, 46%uint63); (21%uint63, 46%uint63); (24%uint63, 59%uint63); (25%uint63, 59%uint63); (26%uint63, 59%uint63); (27%uint63, 46%uint63); (4%uint63, 22%uint63); (9%uint63, 31%uint63); (9%uint63, 32%uint63); (9%uint63, 33%uint63); (36%uint63, 59%uint63); (34%uint63, 46%uint63); (35%uint63, 46%uint63); (35%uint63, 46%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (38%uint63, 59%uint63); (38%uint63, 59%uint63); (9%uint63, 37%uint63); (4%uint63, 30%uint63); (9%uint63, 37%uint63); (43%uint63, 40%uint63); (57%uint63, 41%uint63); (57%uint63, 63%uint63); (57%uint63, 41%uint63); (11%uint63, 59%uint63); (52%uint63, 59%uint63); (44%uint63, 61%uint63); (43%uint63, 42%uint63); (52%uint63, 59%uint63); (57%uint63, 41%uint63); (52%uint63, 59%uint63); (57%uint63, 41%uint63); (57%uint63, 41%uint63); (9%uint63, 23%uint63); (52%uint63, 59%uint63); (57%uint63, 41%uint63); (57%uint63, 41%uint63); (52%uint63, 59%uint63); (11%uint63, 59%uint63); (52%uint63, 59%uint63); (4%uint63, 45%uint63); (47%uint63, 61%uint63); (43%uint63, 48%uint63); (49%uint63, 61%uint63); (57%uint63, 63%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (49%uint63, 21%uint63); (2%uint63, 60%uint63); (51%uint63, 21%uint63); (2%uint63, 61%uint63); (53%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (2%uint63, 50%uint63); (39%uint63, 21%uint63); (2%uint63, 52%uint63); (41%uint63, 21%uint63); (2%uint63, 54%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 55%uint63); (44%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (19%uint63, 21%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_074_00 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD1RG_0LB0RA_1LD1LB_1RD1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD1LG_0RB0LA_1RD1RB_1LD1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_01 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RA_0LA1LE_0LC1LC_0RG0LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LA_0RA1RE_0RC1RC_0LG0RD_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_02 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LD_1RA1LC_1RB0LC_1RG1LG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RD_1LA1RC_1LB0RC_1LG1RG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0RE_1RE0LF_0LA1RG_1LD1LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD0LE_1LE0RF_0RA1LG_1RD1RC_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_04 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD0LB_1LE0RA_1LF0LD_1RA1LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD0RB_1RE0LA_1RF0RD_1LA1RD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_05 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD0LE_1LC1RB_1LF0LE_1RA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD0RE_1RC1LB_1RF0RE_1LA0RD_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_06 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LE_1LE1RC_0RF0LF_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RE_1RE1LC_0LF0RF_1LA0RC_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_07 : ~halts (TM_from_str "1RB1RG_0LC---_1LF0RD_1RE0LB_1RC0RE_1RG1LC_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC---_1RF0LD_1LE0RB_1LC0LE_1LG1RC_0LC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_08 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RA1LD_0RE1LF_1RC0RD_1LC1LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LA1RD_0LE1RF_1LC0LD_1RC1RB_---0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_09 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RC1RD_1LE---_0RA0LB_0LE0RD_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LC1LD_1RE---_0LA0RB_0RE0LD_1LE0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_10 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1RD_1LE---_0RA0LB_0LE0RD_1RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1LD_1RE---_0LA0RB_0RE0LD_1LE0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_11 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LA0RD_1RE---_1LF0LF_1LB0LE_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RA0LD_1LE---_1RF0RF_1RB0RE_1LB0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_12 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LA1RD_0LE---_0RF1LF_1LB0LF_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RA1LD_0RE---_0LF1RF_1RB0RF_1LE0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LG0RD_1RE---_1LF0LF_1LB0LE_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RG0LD_1LE---_1RF0RF_1RB0RE_1LB0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_14 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RE1LD_0LC0LB_1RF---_0RA1LC_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LA_1LE1RD_0RC0RB_1LF---_0LA1RC_1LA0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_15 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RE1RD_1LE---_1RF0LB_1LG1RC_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LB_0LE1LD_1RE---_1LF0RB_1RG1LC_1RA0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_16 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA1LD_1LB0LD_1RF1RG_---0RA_1RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1RA1RD_1RB0RD_1LF1LG_---0LA_1LC0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_17 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA0RD_1LB0RC_0LF0LE_1LC1LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA0LD_1RB0LC_0RF0RE_1RC1RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_18 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA0RD_1LB0RC_0LF0LE_1LC1LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA0LD_1RB0LC_0RF0RE_1RC1RE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_19 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA0RD_1LB0RG_0LF0LE_1LC1LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA0LD_1RB0LG_0RF0RE_1RC1RE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_20 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_1LB0LD_1RF0RA_0RD0RD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA1RD_1RB0RD_1LF0LA_0LD0LD_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_21 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_1LB1LC_1RC1RF_1RB1RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA1RD_1RB1RC_1LC1LF_1LB1LF_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_22 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RF1LD_1RE1LF_0RG0RC_1RB0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1RC_1LF1RD_1LE1RF_0LG0LC_1LB0RD_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_23 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD1LA_1LE1LB_1RF1LC_0RA0RF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1RD_1RD1RA_1RE1RB_1LF1RC_0LA0LF_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_24 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD0LB_1LE0RF_0LB1LC_---1RA_0RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD0RB_1RE0LF_0RB1RC_---1LA_0LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_25 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD0LB_1LE0RF_1RE1LC_---1RA_0RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LD0RB_1RE0LF_1LE1RC_---1LA_0LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_26 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE0LD_0LB0RC_0RA1RD_0LC1LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1RF_1LE0RD_0RB0LC_0LA1LD_0RC1RD_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_27 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RF1LD_1LE0RF_1LC0LE_---0RA_1RD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LB_1LF1RD_1RE0LF_1RC0RE_---0LA_1LD1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_28 : ~halts (TM_from_str "1RB1RG_0LC1RC_---1RD_1LE0LD_1RF1LF_1LD0RA_0RE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LC_---1LD_1RE0RD_1LF1RF_1RD0LA_0LE1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_29 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LE0RD_1LC0LC_1LF1LB_1RA0RF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LC_1RE0LD_1RC0RC_1RF1RB_1LA0LF_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_30 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LD1LC_1RE0LA_1RB---_0RA1RD_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LF_0RD1RC_1LE0RA_1LB---_0LA1LD_1RG0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_31 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD0LD_1LE1LC_1LA0RE_---1RE_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD0RD_1RE1RC_1RA0LE_---1LE_1RD1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_32 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LG1LD_1RC0LE_1LA0RA_0RA---_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LF_1RG1RD_1LC0RE_1RA0LA_0LA---_1LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_33 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LF_1RE1RD_0RF1LD_1LG0RA_0LC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RF_1LE1LD_0LF1RD_1RG0LA_0RC1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_34 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LF_1RE1RD_0RF1RD_1LG0RA_0LC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RF_1LE1LD_0LF1LD_1RG0LA_0RC1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_35 : ~halts (TM_from_str "1RB1RG_0RC---_1LC0RD_1RA0LE_1LF0RA_0LA0LF_0LG0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_1RC0LD_1LA0RE_1RF0LA_0RA0RF_0RG0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_36 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_0RE0RA_1LF0LA_0LG0LF_1LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RC_0LE0LA_1RF0RA_0RG0RF_1RD0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_37 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0RE1RC_1RF0LF_0LA0LG_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0LE1LC_1LF0RF_0RA0RG_1RE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_38 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RB_0RE1RC_1RF0LF_0LA0LG_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LB_0LE1LC_1LF0RF_0RA0RG_1RE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_39 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LB1LD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RB1RD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_40 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD0RE_0LE0LD_1RA0LF_1LE0LC_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD0LE_0RE0RD_1LA0RF_1RE0RC_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_41 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1LD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1RD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_42 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_43 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD---_1RE1LF_1LD0RG_1LE0LG_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RD_0LD---_1LE1RF_1RD0LG_1RE0RG_1LE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_44 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LC1RD_1RF1LE_0LD0LF_0RA0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RC1LD_1LF1RE_0RD0RF_0LA0LD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_45 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RA_1LB1LE_0LF0LE_0LD0RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LA_1RB1RE_0RF0RE_0RD0LA_0RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_46 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RF_0LE0RA_1LB1LD_0LA0LF_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LF_0RE0LA_1RB1RD_0RA0RF_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_47 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1LD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1RD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_48 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1RC0LF_1LD0LD_0RA0RF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1LC0RF_1RD0RD_0LA0LF_0RE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_49 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1RC0LF_1LD0LD_0RA0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1LC0RF_1RD0RD_0LA0LF_0LE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_074_50 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_1RC0LF_1LD0LD_0RA0RF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_1LC0RF_1RD0RD_0LA0LF_1RD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_51 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LC1RD_0RA0RE_1RD1LF_0LE0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RC1LD_0LA0LE_1LD1RF_0RE0RD_1LA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_52 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD---_1LE0RG_1RA1LF_1LD0LG_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD---_1RE0LG_1LA1RF_1RD0RG_1LD0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_53 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD---_1LE0RG_1RD1LF_1LD0LG_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD---_1RE0LG_1LD1RF_1RD0RG_1LD0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_54 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0LA_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0RA_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_55 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0LB_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0RB_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_56 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0LC_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0RC_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_57 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0LG_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0RG_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_58 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_59 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RE_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LE_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_60 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RF_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LF_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_61 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RG_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LG_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_62 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LA_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RA_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_63 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LC_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RC_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_64 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_65 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LE_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RE_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_66 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LF_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RF_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_67 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1LG_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1RG_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_68 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RC_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LC_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_69 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_70 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RE_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LE_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_71 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RF_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LF_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_72 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RG_0LE0LF_1RF1LD_0RA0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LG_0RE0RF_1LF1RD_0LA0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_73 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1LF1LF_1RA0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1RF1RF_1LA0LE_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_74 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1LF1LF_1RA1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1RF1RF_1LA1LA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_75 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1LF1LF_1RE1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1RF1RF_1LE1LA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_76 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1RC1LF_1RA0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1LC1RF_1LA0LE_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_77 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1RC1LF_1RA1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1LC1RF_1LA1LA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_78 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LD_1LC1LB_1RC1LF_1RE1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RD_1RC1RB_1LC1RF_1LE1LA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_79 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LE_0LE0LB_1RA1LF_0LA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RE_0RE0RB_1LA1RF_0RA0RC_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_80 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LE1RF_1RD0LF_1RC1LA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0RE_1RE1LF_1LD0RF_1LC1RA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_074_81 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LE_0RE1RC_1RF0LF_0LA0LB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD1RE_0LE1LC_1LF0RF_0RA0RB_1RD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_82 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RB_0RE1RC_1RF0LF_0LA0LB_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD1LB_0LE1LC_1LF0RF_0RA0RB_1RE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_83 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RE_1LE0LD_1RF0LF_1LD0RB_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD1LE_1RE0RD_1LF0RF_1RD0LB_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_84 : ~halts (TM_from_str "1RB1RG_0RC0RD_0LD1RC_1LE1RA_1LF0LF_1LB0LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_0RD1LC_1RE1LA_1RF0RF_1RB0RB_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_85 : ~halts (TM_from_str "1RB1RG_0RC0RD_0LD1RC_1LE1RA_1LF0LF_1LB0LB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_0RD1LC_1RE1LA_1RF0RF_1RB0RB_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_86 : ~halts (TM_from_str "1RB1RG_0RC0RD_0LD1RC_1LE1RA_1LF0LF_1LB0LB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_0RD1LC_1RE1LA_1RF0RF_1RB0RB_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_87 : ~halts (TM_from_str "1RB1RG_0RC0RD_0LD1RF_1LE0RA_1LA0RF_---1LD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_0RD1LF_1RE0LA_1RA0LF_---1RD_1LA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_88 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RA_0LE0LF_1RF0LC_1RA0LD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LA_0RE0RF_1LF0RC_1LA0RD_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_89 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RE_0LE0LB_1RA0LF_1LE0LC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LE_0RE0RB_1LA0RF_1RE0RC_0RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_90 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RE_0LE0LB_1RA0LF_1LE0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LE_0RE0RB_1LA0RF_1RE0RC_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_91 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RE_0LE0LD_1RA0LF_0RC0LC_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LE_0RE0RD_1LA0RF_0LC0RC_1RE---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_074_92 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RE_0LE1LD_1RA0LF_1LE0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LE_0RE1RD_1LA0RF_1RE0RC_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_074_93 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE1RG_1RA1RF_1LC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE1LG_1LA1LF_1RC1RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_94 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD---_1LE0LB_1RF0LD_0RA1RE_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD---_1RE0RB_1LF0RD_0LA1LE_1LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_95 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD---_1LE0LB_1RF0LD_0RA1RE_1RD1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD---_1RE0RB_1LF0RD_0LA1LE_1LD1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_96 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD---_1LE0LB_1RF0LD_0RA1RE_1RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD---_1RE0RB_1LF0RD_0LA1LE_1LD1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_074_97 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0LD_1LC1LB_0LF1LE_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD0RD_1RC1RB_0RF1RE_1LA1LG_0LA---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_98 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD1RC_1LE0RA_1LF0LE_1RB0LD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD1LC_1RE0LA_1RF0RE_1LB0RD_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_074_99 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LE0RB_0LA0LF_1LC0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RE0LB_0RA0RF_1RC0RD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
