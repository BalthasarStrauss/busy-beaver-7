(* FAR7_071.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 71/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 30%uint63); (7%uint63, 43%uint63); (8%uint63, 43%uint63); (4%uint63, 30%uint63); (6%uint63, 15%uint63); (6%uint63, 16%uint63); (6%uint63, 17%uint63); (12%uint63, 43%uint63); (13%uint63, 43%uint63); (14%uint63, 43%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (11%uint63, 30%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (18%uint63, 43%uint63); (19%uint63, 43%uint63); (20%uint63, 43%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (20%uint63, 43%uint63); (59%uint63, 31%uint63); (60%uint63, 32%uint63); (61%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (14%uint63, 43%uint63); (45%uint63, 30%uint63); (47%uint63, 30%uint63); (8%uint63, 43%uint63); (49%uint63, 30%uint63); (8%uint63, 43%uint63); (51%uint63, 30%uint63); (8%uint63, 43%uint63); (54%uint63, 30%uint63); (8%uint63, 43%uint63); (20%uint63, 43%uint63); (55%uint63, 30%uint63); (8%uint63, 43%uint63); (8%uint63, 43%uint63); (58%uint63, 30%uint63); (58%uint63, 30%uint63); (8%uint63, 43%uint63); (7%uint63, 44%uint63); (7%uint63, 46%uint63); (7%uint63, 48%uint63); (52%uint63, 30%uint63); (7%uint63, 50%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 4%uint63); (3%uint63, 30%uint63); (13%uint63, 55%uint63); (5%uint63, 30%uint63); (14%uint63, 55%uint63); (15%uint63, 30%uint63); (16%uint63, 30%uint63); (17%uint63, 30%uint63); (18%uint63, 30%uint63); (19%uint63, 30%uint63); (20%uint63, 30%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (23%uint63, 55%uint63); (24%uint63, 55%uint63); (25%uint63, 55%uint63); (26%uint63, 55%uint63); (27%uint63, 55%uint63); (28%uint63, 55%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 21%uint63); (12%uint63, 22%uint63); (12%uint63, 22%uint63); (28%uint63, 55%uint63); (39%uint63, 31%uint63); (40%uint63, 32%uint63); (41%uint63, 33%uint63); (42%uint63, 34%uint63); (43%uint63, 35%uint63); (45%uint63, 36%uint63); (47%uint63, 37%uint63); (49%uint63, 38%uint63); (49%uint63, 38%uint63); (13%uint63, 57%uint63); (13%uint63, 59%uint63); (13%uint63, 61%uint63); (13%uint63, 63%uint63); (13%uint63, 63%uint63); (12%uint63, 8%uint63); (13%uint63, 63%uint63); (20%uint63, 30%uint63); (13%uint63, 63%uint63); (20%uint63, 30%uint63); (13%uint63, 63%uint63); (12%uint63, 8%uint63); (12%uint63, 8%uint63); (12%uint63, 8%uint63); (12%uint63, 8%uint63); (12%uint63, 8%uint63); (56%uint63, 30%uint63); (44%uint63, 55%uint63); (58%uint63, 30%uint63); (50%uint63, 55%uint63); (60%uint63, 30%uint63); (51%uint63, 55%uint63); (62%uint63, 30%uint63); (52%uint63, 55%uint63); (62%uint63, 30%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 60%uint63); (2%uint63, 46%uint63); (2%uint63, 60%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (20%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (35%uint63, 26%uint63); (41%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 34%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63); (49%uint63, 21%uint63); (2%uint63, 39%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 40%uint63); (58%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 51%uint63); (2%uint63, 53%uint63); (45%uint63, 21%uint63); (2%uint63, 55%uint63); (46%uint63, 21%uint63); (2%uint63, 57%uint63); (47%uint63, 21%uint63); (2%uint63, 59%uint63); (48%uint63, 21%uint63); (2%uint63, 59%uint63); (48%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (20%uint63, 21%uint63); (60%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (19%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 56%uint63); (47%uint63, 21%uint63); (2%uint63, 58%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 60%uint63); (10%uint63, 61%uint63); (21%uint63, 7%uint63); (24%uint63, 9%uint63); (2%uint63, 17%uint63); (27%uint63, 11%uint63); (2%uint63, 18%uint63); (31%uint63, 12%uint63); (34%uint63, 13%uint63); (38%uint63, 14%uint63); (41%uint63, 15%uint63); (44%uint63, 16%uint63); (44%uint63, 16%uint63); (19%uint63, 61%uint63); (20%uint63, 61%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 25%uint63); (43%uint63, 61%uint63); (2%uint63, 22%uint63); (2%uint63, 32%uint63); (23%uint63, 61%uint63); (47%uint63, 61%uint63); (2%uint63, 35%uint63); (2%uint63, 26%uint63); (48%uint63, 61%uint63); (2%uint63, 29%uint63); (2%uint63, 42%uint63); (28%uint63, 61%uint63); (50%uint63, 61%uint63); (2%uint63, 45%uint63); (30%uint63, 61%uint63); (2%uint63, 33%uint63); (50%uint63, 61%uint63); (2%uint63, 46%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (2%uint63, 49%uint63); (36%uint63, 61%uint63); (2%uint63, 53%uint63); (2%uint63, 49%uint63); (39%uint63, 61%uint63); (40%uint63, 61%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (40%uint63, 61%uint63); (2%uint63, 55%uint63); (56%uint63, 61%uint63); (57%uint63, 61%uint63); (58%uint63, 61%uint63); (59%uint63, 61%uint63); (59%uint63, 61%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (21%uint63, 62%uint63); (21%uint63, 63%uint63); (24%uint63, 9%uint63); (24%uint63, 9%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (2%uint63, 36%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (45%uint63, 21%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 53%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (52%uint63, 21%uint63); (2%uint63, 46%uint63); (56%uint63, 21%uint63); (2%uint63, 46%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (39%uint63, 3%uint63); (6%uint63, 22%uint63); (40%uint63, 5%uint63); (7%uint63, 23%uint63); (46%uint63, 8%uint63); (50%uint63, 9%uint63); (10%uint63, 31%uint63); (12%uint63, 33%uint63); (50%uint63, 11%uint63); (13%uint63, 33%uint63); (50%uint63, 14%uint63); (50%uint63, 15%uint63); (16%uint63, 33%uint63); (17%uint63, 33%uint63); (50%uint63, 18%uint63); (50%uint63, 19%uint63); (20%uint63, 33%uint63); (20%uint63, 33%uint63); (50%uint63, 19%uint63); (26%uint63, 32%uint63); (34%uint63, 41%uint63); (35%uint63, 42%uint63); (50%uint63, 36%uint63); (24%uint63, 53%uint63); (40%uint63, 25%uint63); (50%uint63, 43%uint63); (27%uint63, 53%uint63); (50%uint63, 44%uint63); (29%uint63, 53%uint63); (57%uint63, 42%uint63); (26%uint63, 32%uint63); (58%uint63, 42%uint63); (40%uint63, 28%uint63); (40%uint63, 30%uint63); (12%uint63, 45%uint63); (48%uint63, 22%uint63); (51%uint63, 22%uint63); (39%uint63, 37%uint63); (39%uint63, 38%uint63); (26%uint63, 32%uint63); (26%uint63, 32%uint63); (12%uint63, 61%uint63); (12%uint63, 61%uint63); (58%uint63, 42%uint63); (39%uint63, 47%uint63); (59%uint63, 22%uint63); (46%uint63, 8%uint63); (63%uint63, 22%uint63); (39%uint63, 49%uint63); (46%uint63, 8%uint63); (50%uint63, 44%uint63); (35%uint63, 42%uint63); (60%uint63, 53%uint63); (62%uint63, 53%uint63); (52%uint63, 53%uint63); (40%uint63, 54%uint63); (40%uint63, 55%uint63); (46%uint63, 8%uint63); (50%uint63, 44%uint63); (58%uint63, 42%uint63); (50%uint63, 44%uint63); (46%uint63, 8%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 4%uint63); (2%uint63, 5%uint63); (3%uint63, 7%uint63); (6%uint63, 10%uint63); (9%uint63, 29%uint63); (11%uint63, 33%uint63); (8%uint63, 18%uint63); (17%uint63, 48%uint63); (14%uint63, 20%uint63); (13%uint63, 30%uint63); (22%uint63, 49%uint63); (15%uint63, 32%uint63); (24%uint63, 21%uint63); (12%uint63, 51%uint63); (19%uint63, 38%uint63); (16%uint63, 52%uint63); (42%uint63, 26%uint63); (25%uint63, 32%uint63); (37%uint63, 49%uint63); (27%uint63, 46%uint63); (50%uint63, 49%uint63); (22%uint63, 49%uint63); (31%uint63, 32%uint63); (58%uint63, 47%uint63); (28%uint63, 18%uint63); (23%uint63, 52%uint63); (22%uint63, 49%uint63); (41%uint63, 46%uint63); (55%uint63, 63%uint63); (62%uint63, 29%uint63); (35%uint63, 33%uint63); (34%uint63, 52%uint63); (36%uint63, 33%uint63); (62%uint63, 29%uint63); (58%uint63, 54%uint63); (40%uint63, 32%uint63); (43%uint63, 32%uint63); (56%uint63, 32%uint63); (50%uint63, 49%uint63); (59%uint63, 63%uint63); (44%uint63, 52%uint63); (60%uint63, 46%uint63); (39%uint63, 18%uint63); (45%uint63, 52%uint63); (42%uint63, 26%uint63); (42%uint63, 26%uint63); (50%uint63, 49%uint63); (22%uint63, 49%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (56%uint63, 32%uint63); (17%uint63, 48%uint63); (17%uint63, 48%uint63); (58%uint63, 54%uint63); (22%uint63, 49%uint63); (19%uint63, 38%uint63); (53%uint63, 52%uint63); (59%uint63, 63%uint63); (57%uint63, 18%uint63); (19%uint63, 38%uint63); (60%uint63, 46%uint63); (24%uint63, 21%uint63); (13%uint63, 30%uint63); (50%uint63, 49%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 49%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 40%uint63); (48%uint63, 21%uint63); (39%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 41%uint63); (43%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (57%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 38%uint63); (45%uint63, 21%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 61%uint63); (7%uint63, 63%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 63%uint63); (11%uint63, 63%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 63%uint63); (15%uint63, 63%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (51%uint63, 26%uint63); (53%uint63, 27%uint63); (55%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (2%uint63, 31%uint63); (38%uint63, 63%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (40%uint63, 63%uint63); (40%uint63, 63%uint63); (30%uint63, 63%uint63); (2%uint63, 49%uint63); (32%uint63, 63%uint63); (2%uint63, 49%uint63); (33%uint63, 63%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (2%uint63, 59%uint63); (2%uint63, 37%uint63); (2%uint63, 60%uint63); (2%uint63, 39%uint63); (2%uint63, 62%uint63); (20%uint63, 63%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 41%uint63); (2%uint63, 62%uint63); (2%uint63, 42%uint63); (2%uint63, 62%uint63); (2%uint63, 43%uint63); (2%uint63, 62%uint63); (2%uint63, 43%uint63); (45%uint63, 63%uint63); (47%uint63, 63%uint63); (44%uint63, 22%uint63); (52%uint63, 63%uint63); (44%uint63, 22%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (19%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (62%uint63, 21%uint63); (2%uint63, 57%uint63); (63%uint63, 21%uint63); (2%uint63, 58%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (50%uint63, 23%uint63); (52%uint63, 24%uint63); (54%uint63, 25%uint63); (55%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 39%uint63); (33%uint63, 21%uint63); (2%uint63, 41%uint63); (35%uint63, 21%uint63); (2%uint63, 43%uint63); (37%uint63, 21%uint63); (2%uint63, 43%uint63); (37%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 46%uint63); (42%uint63, 21%uint63); (2%uint63, 46%uint63); (42%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (2%uint63, 36%uint63); (2%uint63, 60%uint63); (2%uint63, 38%uint63); (2%uint63, 61%uint63); (2%uint63, 38%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (19%uint63, 21%uint63); (2%uint63, 57%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (2%uint63, 38%uint63); (43%uint63, 21%uint63); (2%uint63, 38%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 40%uint63); (60%uint63, 21%uint63); (2%uint63, 41%uint63); (62%uint63, 21%uint63); (2%uint63, 42%uint63); (62%uint63, 21%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (42%uint63, 26%uint63); (43%uint63, 27%uint63); (44%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 52%uint63); (2%uint63, 36%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (59%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 60%uint63); (53%uint63, 21%uint63); (2%uint63, 62%uint63); (54%uint63, 21%uint63); (2%uint63, 62%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (36%uint63, 27%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (19%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (2%uint63, 33%uint63); (43%uint63, 21%uint63); (2%uint63, 33%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 40%uint63); (60%uint63, 21%uint63); (2%uint63, 41%uint63); (62%uint63, 21%uint63); (2%uint63, 42%uint63); (62%uint63, 21%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (35%uint63, 23%uint63); (37%uint63, 24%uint63); (39%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 60%uint63); (2%uint63, 51%uint63); (2%uint63, 61%uint63); (2%uint63, 51%uint63); (2%uint63, 62%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 53%uint63); (45%uint63, 21%uint63); (2%uint63, 55%uint63); (46%uint63, 21%uint63); (2%uint63, 57%uint63); (46%uint63, 21%uint63); (2%uint63, 57%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (27%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 28%uint63); (2%uint63, 48%uint63); (36%uint63, 29%uint63); (37%uint63, 30%uint63); (37%uint63, 30%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (15%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63)].
Local Definition dfa_21 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (37%uint63, 26%uint63); (42%uint63, 27%uint63); (49%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (2%uint63, 52%uint63); (2%uint63, 57%uint63); (2%uint63, 35%uint63); (2%uint63, 58%uint63); (2%uint63, 60%uint63); (56%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (59%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 63%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (19%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 45%uint63); (62%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (62%uint63, 21%uint63); (32%uint63, 21%uint63); (38%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 53%uint63); (36%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 54%uint63); (41%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_22 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (39%uint63, 22%uint63); (44%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (53%uint63, 26%uint63); (54%uint63, 27%uint63); (56%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 55%uint63); (33%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 55%uint63); (43%uint63, 21%uint63); (34%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 59%uint63); (46%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 36%uint63); (2%uint63, 60%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (2%uint63, 35%uint63); (2%uint63, 61%uint63); (2%uint63, 37%uint63); (2%uint63, 62%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (42%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_23 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (40%uint63, 22%uint63); (42%uint63, 23%uint63); (43%uint63, 24%uint63); (44%uint63, 25%uint63); (45%uint63, 26%uint63); (47%uint63, 27%uint63); (49%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 35%uint63); (55%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 41%uint63); (19%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (33%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_071_00 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD1LE_1LC0RF_0LD0LC_1RG---_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1RG_1LD1RE_1RC0LF_0RD0RC_1LG---_1RB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_01 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RA_1LB1LE_0LC0LE_---1RG_1RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0LA_1RB1RE_0RC0RE_---1LG_1LE1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_02 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RA_1LE1LD_1LF0RE_1LB0LF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LA_1RE1RD_1RF0LE_1RB0RF_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LG0RD_1RE0LC_1RF0RA_1RC0RD_1LD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC---_0RG0LD_1LE0RC_1LF0LA_1LC0LD_1RD1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1RD_1LE0RD_1RC1LF_1LD0LE_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC---_1LG1LD_1RE0LD_1LC1RF_1RD0RE_1LA0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_05 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RF1LD_1LE0RA_1LB0LC_0RG---_1RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RB_1LF1RD_1RE0LA_1RB0RC_0LG---_1LB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_06 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RA1LD_1LE0RA_1RD0LB_0RD1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RE_0LA1RD_1RE0LA_1LD0RB_0LD1LG_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_07 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LF1RD_0LB1RB_1LB0RG_1RA0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RE_1RF1LD_0RB1LB_1RB0LG_1LA0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_08 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LF1RD_0LB1RD_1LB0RG_1RA0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RE_1RF1LD_0RB1LD_1RB0LG_1LA0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_09 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0LD_1LB0LD_0RA---_0LG0RE_1LD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RF_1LE0RD_1RB0RD_0LA---_0RG0LE_1RD1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RC_0LE0LF_1RF0RB_1RA0RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LC_0RE0RF_1LF0LB_1LA0LE_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RC_0LE0LF_1RF0RB_1RA0RE_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LC_0RE0RF_1LF0LB_1LA0LE_---1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_12 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG0RD_1LE---_1LF0LE_1RA0LG_1LE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LG0LD_1RE---_1RF0RE_1LA0RG_1RE0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LE0LD_1LC0RA_1RA1LD_1RG1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0LD_0RE0RD_1RC0LA_1LA1RD_1LG1RC_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_071_14 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LE0LD_1LC0RA_1RF1LD_1RG1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC0LD_0RE0RD_1RC0LA_1LF1RD_1LG1RC_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_15 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LA0LD_1LE1LD_1LB0RE_---1RG_1RF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0RC1LC_1RA0RD_1RE1RD_1RB0LE_---1LG_1LF1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_16 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE0LG_1RC1LC_1RE0LE_0LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE0RG_1LC1RC_1LE0RE_0RC0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_17 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RA_0RE1LF_0RC1RC_0LG0RD_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LA_0LE1RF_0LC1LC_0RG0LD_0RA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_18 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LC_1LE1RA_0RB1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RC_1RE1LA_0LB1RF_0RG0LE_0RA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_19 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LF_1LE0LG_1RA0LD_0RA0RD_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RF_1RE0RG_1LA0RD_0LA0LD_0LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_20 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RA_1LE1LG_0RB1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1LA_1RE1RG_0LB1RF_0RG0LE_0RA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_21 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RA_1LE1RA_0RB1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1LA_1RE1LA_0LB1RF_0RG0LE_0RA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_22 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RF_1LE0LG_1RA0LD_0RA0RD_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1LF_1RE0RG_1LA0RD_0LA0LD_0LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_23 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RF_1LE0LG_1RC0LD_0RA0RD_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1LF_1RE0RG_1LC0RD_0LA0LD_0LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_24 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD---_1LE0LF_1LG0RF_1RE0RA_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD---_1RE0RF_1RG0LF_1LE0LA_1LA1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_25 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD---_1LE0LF_1LG0RF_1RE0RA_1RE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD---_1RE0RF_1RG0LF_1LE0LA_1LE1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_26 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1LF_1RE1LC_0RG1LF_1RG0LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1RF_1LE1RC_0LG1RF_1LG0RD_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_27 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD1RC_1RE0RG_1LF0LB_1RD0LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RD_0RD1LC_1LE0LG_1RF0RB_1LD0RE_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_28 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_1RB0LB_1RC1LF_0LD0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LA_1LB0RB_1LC1RF_0RD0LG_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_29 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0LD_1LC1LB_0LA1LG_0RA---_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD0RD_1RC1RB_0RA1RG_0LA---_1LA0LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_30 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0LD_1LC1LB_0LA1LG_0RA---_1RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD0RD_1RC1RB_0RA1RG_0LA---_1LA1LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_31 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0LD_1LC1LB_0LA1LG_0RA---_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD0RD_1RC1RB_0RA1RG_0LA---_1LE1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_32 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD---_1LE0LF_1LG0RF_1RE0RA_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RG_1RD---_1RE0RF_1RG0LF_1LE0LA_1LA1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_33 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD---_1LE0LF_1LG0RF_1RE0RA_1RE1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RG_1RD---_1RE0RF_1RG0LF_1LE0LA_1LE1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_34 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RC_1LE0RG_1LF0RF_0RD0LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RG_1RD1LC_1RE0LG_1RF0LF_0LD0RF_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_35 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD0RE_1RE0LA_0LA0RA_1LB---_0LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD0LE_1LE0RA_0RA0LA_1RB---_0RE1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_36 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD0RE_1RE1LB_0LA0RA_1LB---_0LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD0LE_1LE1RB_0RA0LA_1RB---_0RE1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_37 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_0LE0LB_1LF1LD_1RA0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_0RE0RB_1RF1RD_1LA0LC_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_38 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RC_1LE0LB_1RA0LC_1RG0RC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LC_1RE0RB_1LA0RC_1LG0LC_---1LD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_39 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_0LE0LB_1LF1LD_1RA0RC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_0RE0RB_1RF1RD_1LA0LC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_40 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_0LE0LB_1LF1LD_1RA0RC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_0RE0RB_1RF1RD_1LA0LC_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_41 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LE0RG_1RA1LF_0LE0LB_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD0RE_1RE0LG_1LA1RF_0RE0RB_0RF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_42 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_0LE0LB_1LF1LD_1RG1LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD1RE_0RE0RB_1RF1RD_1LG1RE_---1LD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_43 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD1RG_1LE0RA_1LA1LE_1RA0LG_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LD_0RD1LG_1RE0LA_1RA1RE_1LA0RG_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_44 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0RA_0LE1LG_1RF0LC_0RA---_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0LA_0RE1RG_1LF0RC_0LA---_0LE0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_45 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LC1RD_---1LE_1LG0RA_1RA0LD_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LE_1RC1LD_---1RE_1RG0LA_1LA0RD_1RA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_46 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LC1RD_---1LE_1LG0RA_1RA0LD_1LA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LE_1RC1LD_---1RE_1RG0LA_1LA0RD_1RA1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_47 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD---_1LE1LB_1RD1LF_0LB0LE_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_0RD---_1RE1RB_1LD1RF_0RB0RE_1LD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_48 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RE_0LC1LA_1RF1LG_---0LD_1LC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LE_0RC1RA_1LF1RG_---0RD_1RC0LB") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_49 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LA_1LE0LE_1RA1LD_---0RC_0LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0RA_1RE0RE_1LA1RD_---0LC_0RG0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_50 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LD_1LE1LB_1RA0LD_0RA---_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0RD_1RE1RB_1LA0RD_0LA---_0RE1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_51 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LD_1LE1LB_1RA0LD_0RA---_0LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0RD_1RE1RB_1LA0RD_0LA---_0RE1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_52 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1LF_1LE0LB_1RA0LD_0RA0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1RF_1RE0RB_1LA0RD_0LA0LD_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_53 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1LF_1LE0LB_1RA0LD_0RA0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1RF_1RE0RB_1LA0RD_0LA0LD_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_54 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RF_1LE0LB_1RA0LD_0RA0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LF_1RE0RB_1LA0RD_0LA0LD_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_55 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RF_1LE0LB_1RA0LD_0RA0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LF_1RE0RB_1LA0RD_0LA0LD_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_56 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RF_1LE0LB_1RC0LD_0RA0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LF_1RE0RB_1LC0RD_0LA0LD_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_57 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RF_1LE0LB_1RC0LD_0RA0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LF_1RE0RB_1LC0RD_0LA0LD_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_58 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RG_1LE1LB_1RA0LD_0RA---_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LG_1RE1RB_1LA0RD_0LA---_0RE1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_59 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RG_1LE1LB_1RA0LD_0RA---_0LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LG_1RE1RB_1LA0RD_0LA---_0RE1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_60 : ~halts (TM_from_str "1RB1RF_0RC1LD_1RD1RA_1LE0RG_1RA0LF_0LE1LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1RD_1LD1LA_1RE0LG_1LA0RF_0RE1RD_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_61 : ~halts (TM_from_str "1RB1RF_0RC1LG_0LD0RA_0LE0LG_1RE1LC_1LD---_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1RG_0RD0LA_0RE0RG_1LE1RC_1RD---_0RC0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_62 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LD_1LE0LF_1RB0LD_0RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RD_1RE0RF_1LB0RD_0LA0LG_1RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_63 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LD_1LE0LF_1RB0LD_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RD_1RE0RF_1LB0RD_0LA0LG_1LF---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_64 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LD_1LE1LG_1RA0LD_0RA---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RD_1RE1RG_1LA0RD_0LA---_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_65 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LD_1LE1LG_1RA0LD_0RA---_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RD_1RE1RG_1LA0RD_0LA---_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_66 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0LA_1LC0LF_0RA0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0RA_1RC0RF_0LA0LG_0LD---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_67 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0LA_1LC0LF_0RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0RA_1RC0RF_0LA0LG_0LE---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_68 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0LA_1LC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0RA_1RC0RF_0LA0LG_1LF---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_69 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0RA_1LC0LF_0RA0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0LA_1RC0RF_0LA0LG_0LD---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_70 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0RA_1LC0LF_0RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0LA_1RC0RF_0LA0LG_0LE---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_71 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0RA_1LC0LF_0RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0LA_1RC0RF_0LA0LG_1RF---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_72 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0RA_1LC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0LA_1RC0RF_0LA0LG_1LF---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_73 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC0RA_1LC0LF_0RA1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC0LA_1RC0RF_0LA1LG_1RD---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_74 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1LB_1LC1LG_0RA---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1RB_1RC1RG_0LA---_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_75 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1LB_1LC1LG_0RA---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1RB_1RC1RG_0LA---_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_76 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1RA_1LC0LF_0RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1LA_1RC0RF_0LA0LG_1RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_77 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1RA_1LC0LF_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1LA_1RC0RF_0LA0LG_1LF---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_78 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1RF_1LC1LG_0RA---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1LF_1RC1RG_0LA---_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_79 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LC1RF_1LC1LG_0RA---_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RC1LF_1RC1RG_0LA---_0LC0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_80 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LD1LB_1LC1LG_0RA---_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RD1RB_1RC1RG_0LA---_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_81 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD0LE_1LD1LB_1LC1LG_0RA---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD0RE_1RD1RB_1RC1RG_0LA---_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_82 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1LG_1LE1LG_1RA0LD_0RA---_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD1RG_1RE1RG_1LA0RD_0LA---_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_83 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1RG_1LE1LG_1RA0LD_0RA---_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD1LG_1RE1RG_1LA0RD_0LA---_0LE0LA") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_84 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1RG_1LE1LG_1RA0LD_1LC---_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD1LG_1RE1RG_1LA0RD_1RC---_0LE0LA") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_85 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1RG_1LE1LF_1RB1LD_0LE0RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1LG_1RE1RF_1LB1RD_0RE0LA_---0RA") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_86 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1RG_1LE1LF_1RB1LD_0LE0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1LG_1RE1RF_1LB1RD_0RE0LA_---0RE") dfa_22 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_87 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1RG_1LE1LF_1RB1LD_0RC0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1LG_1RE1RF_1LB1RD_0LC0LA_---0RE") dfa_23 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_88 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0LF_0RE1LF_0LF---_1LC1RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0RF_0LE1RF_0RF---_1RC1LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_89 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0LF_0RE1LF_1LB---_1LC1RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0RF_0LE1RF_1RB---_1RC1LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_90 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0LF_0RE1LF_1LF---_1LC1RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0RF_0LE1RF_1RF---_1RC1LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_91 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0LF_0RE1LF_1RF---_1LC1RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0RF_0LE1RF_1LF---_1RC1LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_92 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1RG_1LE1LF_1RB1LD_0LE0RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD1LG_1RE1RF_1LB1RD_0RE0LA_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_93 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1RG_1LE1LF_1RB1LD_0LE0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD1LG_1RE1RF_1LB1RD_0RE0LA_---0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_94 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RG_1LE0LC_0LA0RA_1LD---_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LC_0RD0LG_1RE0RC_0RA0LA_1RD---_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_071_95 : ~halts (TM_from_str "1RB1RF_0RC1RE_1RD0LD_1LE0LF_1RB0LD_0RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LE_1LD0RD_1RE0RF_1LB0RD_0LA0LG_1RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_96 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RC_0LE0RA_1LF0LE_1RD0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LC_0RE0LA_1RF0RE_1LD0RC_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_071_97 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD0LE_1LE0LG_0LA0LD_1LC---_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD0RE_1RE0RG_0RA0RD_1RC---_1LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_071_98 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LE_1LC0RF_0LD0LA_1RG1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RB0RC_1LD0RE_1RC0LF_0RD0RA_1LG1LA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_071_99 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0LD_1LE1RB_1RA1LG_1RE0RC_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0RD_1RE1LB_1LA1RG_1LE0LC_0RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
