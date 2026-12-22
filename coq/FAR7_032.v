(* FAR7_032.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 32/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 24%uint63); (12%uint63, 3%uint63); (7%uint63, 31%uint63); (13%uint63, 32%uint63); (14%uint63, 34%uint63); (15%uint63, 35%uint63); (18%uint63, 33%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (25%uint63, 39%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (22%uint63, 41%uint63); (23%uint63, 42%uint63); (27%uint63, 40%uint63); (27%uint63, 40%uint63); (12%uint63, 8%uint63); (26%uint63, 45%uint63); (28%uint63, 46%uint63); (29%uint63, 47%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (55%uint63, 56%uint63); (30%uint63, 52%uint63); (12%uint63, 11%uint63); (30%uint63, 52%uint63); (12%uint63, 16%uint63); (12%uint63, 17%uint63); (12%uint63, 17%uint63); (55%uint63, 61%uint63); (43%uint63, 44%uint63); (49%uint63, 48%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (55%uint63, 61%uint63); (53%uint63, 50%uint63); (54%uint63, 51%uint63); (18%uint63, 59%uint63); (55%uint63, 63%uint63); (62%uint63, 51%uint63); (62%uint63, 51%uint63); (62%uint63, 51%uint63); (55%uint63, 63%uint63); (18%uint63, 59%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (62%uint63, 51%uint63); (18%uint63, 59%uint63); (18%uint63, 59%uint63); (60%uint63, 32%uint63); (55%uint63, 56%uint63); (58%uint63, 35%uint63); (23%uint63, 42%uint63); (49%uint63, 48%uint63); (12%uint63, 57%uint63); (55%uint63, 56%uint63); (18%uint63, 59%uint63); (55%uint63, 56%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 25%uint63); (11%uint63, 3%uint63); (7%uint63, 31%uint63); (17%uint63, 32%uint63); (15%uint63, 34%uint63); (16%uint63, 35%uint63); (18%uint63, 33%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (11%uint63, 5%uint63); (24%uint63, 39%uint63); (27%uint63, 42%uint63); (27%uint63, 42%uint63); (22%uint63, 40%uint63); (23%uint63, 41%uint63); (11%uint63, 6%uint63); (11%uint63, 8%uint63); (26%uint63, 45%uint63); (28%uint63, 46%uint63); (29%uint63, 47%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (30%uint63, 53%uint63); (52%uint63, 60%uint63); (11%uint63, 12%uint63); (30%uint63, 53%uint63); (11%uint63, 13%uint63); (11%uint63, 14%uint63); (11%uint63, 14%uint63); (52%uint63, 60%uint63); (43%uint63, 44%uint63); (49%uint63, 48%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (54%uint63, 50%uint63); (55%uint63, 51%uint63); (52%uint63, 60%uint63); (18%uint63, 62%uint63); (52%uint63, 60%uint63); (61%uint63, 51%uint63); (63%uint63, 51%uint63); (63%uint63, 51%uint63); (52%uint63, 60%uint63); (18%uint63, 62%uint63); (52%uint63, 60%uint63); (52%uint63, 60%uint63); (17%uint63, 59%uint63); (63%uint63, 51%uint63); (18%uint63, 62%uint63); (18%uint63, 62%uint63); (57%uint63, 35%uint63); (23%uint63, 58%uint63); (55%uint63, 51%uint63); (43%uint63, 44%uint63); (52%uint63, 60%uint63); (18%uint63, 62%uint63); (49%uint63, 48%uint63); (18%uint63, 62%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 25%uint63); (12%uint63, 3%uint63); (7%uint63, 31%uint63); (17%uint63, 32%uint63); (15%uint63, 33%uint63); (16%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (21%uint63, 38%uint63); (24%uint63, 39%uint63); (12%uint63, 5%uint63); (29%uint63, 40%uint63); (29%uint63, 40%uint63); (22%uint63, 41%uint63); (23%uint63, 42%uint63); (12%uint63, 6%uint63); (12%uint63, 8%uint63); (26%uint63, 46%uint63); (27%uint63, 47%uint63); (28%uint63, 48%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (30%uint63, 55%uint63); (54%uint63, 56%uint63); (12%uint63, 11%uint63); (12%uint63, 13%uint63); (12%uint63, 14%uint63); (30%uint63, 55%uint63); (12%uint63, 14%uint63); (54%uint63, 60%uint63); (43%uint63, 44%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (45%uint63, 49%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (54%uint63, 60%uint63); (52%uint63, 50%uint63); (53%uint63, 51%uint63); (18%uint63, 59%uint63); (54%uint63, 62%uint63); (18%uint63, 59%uint63); (63%uint63, 51%uint63); (63%uint63, 51%uint63); (63%uint63, 51%uint63); (54%uint63, 62%uint63); (54%uint63, 62%uint63); (54%uint63, 62%uint63); (18%uint63, 59%uint63); (18%uint63, 59%uint63); (61%uint63, 32%uint63); (63%uint63, 51%uint63); (54%uint63, 56%uint63); (23%uint63, 42%uint63); (57%uint63, 34%uint63); (45%uint63, 49%uint63); (54%uint63, 56%uint63); (12%uint63, 58%uint63); (54%uint63, 56%uint63); (18%uint63, 59%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (15%uint63, 2%uint63); (16%uint63, 30%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (25%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (29%uint63, 37%uint63); (29%uint63, 37%uint63); (15%uint63, 3%uint63); (15%uint63, 4%uint63); (15%uint63, 5%uint63); (14%uint63, 11%uint63); (14%uint63, 12%uint63); (14%uint63, 13%uint63); (15%uint63, 6%uint63); (15%uint63, 7%uint63); (15%uint63, 8%uint63); (15%uint63, 9%uint63); (15%uint63, 10%uint63); (15%uint63, 10%uint63); (14%uint63, 17%uint63); (14%uint63, 18%uint63); (14%uint63, 19%uint63); (14%uint63, 20%uint63); (14%uint63, 21%uint63); (14%uint63, 22%uint63); (14%uint63, 22%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (59%uint63, 39%uint63); (60%uint63, 40%uint63); (61%uint63, 41%uint63); (62%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (63%uint63, 44%uint63); (28%uint63, 36%uint63); (28%uint63, 36%uint63); (15%uint63, 48%uint63); (25%uint63, 33%uint63); (15%uint63, 51%uint63); (15%uint63, 52%uint63); (25%uint63, 33%uint63); (25%uint63, 33%uint63); (15%uint63, 54%uint63); (25%uint63, 33%uint63); (15%uint63, 56%uint63); (25%uint63, 33%uint63); (15%uint63, 56%uint63); (14%uint63, 47%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (14%uint63, 53%uint63); (14%uint63, 55%uint63); (14%uint63, 57%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 39%uint63); (5%uint63, 30%uint63); (8%uint63, 39%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (6%uint63, 14%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (15%uint63, 30%uint63); (16%uint63, 30%uint63); (17%uint63, 30%uint63); (9%uint63, 39%uint63); (10%uint63, 39%uint63); (11%uint63, 39%uint63); (21%uint63, 39%uint63); (22%uint63, 39%uint63); (23%uint63, 39%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (18%uint63, 30%uint63); (19%uint63, 30%uint63); (20%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (23%uint63, 39%uint63); (63%uint63, 31%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (40%uint63, 30%uint63); (8%uint63, 39%uint63); (8%uint63, 39%uint63); (8%uint63, 39%uint63); (41%uint63, 30%uint63); (8%uint63, 39%uint63); (42%uint63, 30%uint63); (8%uint63, 39%uint63); (23%uint63, 39%uint63); (44%uint63, 30%uint63); (46%uint63, 30%uint63); (52%uint63, 30%uint63); (54%uint63, 30%uint63); (8%uint63, 39%uint63); (54%uint63, 30%uint63); (8%uint63, 39%uint63); (6%uint63, 26%uint63); (17%uint63, 30%uint63); (6%uint63, 26%uint63); (17%uint63, 30%uint63); (6%uint63, 26%uint63); (17%uint63, 30%uint63); (17%uint63, 30%uint63); (17%uint63, 30%uint63); (7%uint63, 43%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 30%uint63); (7%uint63, 40%uint63); (8%uint63, 40%uint63); (4%uint63, 30%uint63); (6%uint63, 15%uint63); (6%uint63, 16%uint63); (6%uint63, 17%uint63); (12%uint63, 40%uint63); (13%uint63, 40%uint63); (14%uint63, 40%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (11%uint63, 30%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (18%uint63, 40%uint63); (19%uint63, 40%uint63); (20%uint63, 40%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (20%uint63, 40%uint63); (60%uint63, 31%uint63); (62%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (59%uint63, 40%uint63); (39%uint63, 30%uint63); (61%uint63, 40%uint63); (41%uint63, 30%uint63); (44%uint63, 30%uint63); (61%uint63, 40%uint63); (46%uint63, 30%uint63); (61%uint63, 40%uint63); (49%uint63, 30%uint63); (51%uint63, 30%uint63); (61%uint63, 40%uint63); (53%uint63, 30%uint63); (61%uint63, 40%uint63); (53%uint63, 30%uint63); (61%uint63, 40%uint63); (20%uint63, 40%uint63); (14%uint63, 40%uint63); (14%uint63, 40%uint63); (14%uint63, 40%uint63); (14%uint63, 40%uint63); (6%uint63, 17%uint63); (7%uint63, 42%uint63); (6%uint63, 17%uint63); (7%uint63, 43%uint63); (7%uint63, 45%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 5%uint63); (3%uint63, 30%uint63); (7%uint63, 39%uint63); (8%uint63, 39%uint63); (4%uint63, 30%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (6%uint63, 14%uint63); (15%uint63, 39%uint63); (16%uint63, 39%uint63); (17%uint63, 39%uint63); (9%uint63, 30%uint63); (10%uint63, 30%uint63); (11%uint63, 30%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (21%uint63, 39%uint63); (22%uint63, 39%uint63); (23%uint63, 39%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (23%uint63, 39%uint63); (63%uint63, 31%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (40%uint63, 30%uint63); (59%uint63, 39%uint63); (42%uint63, 30%uint63); (61%uint63, 39%uint63); (44%uint63, 30%uint63); (62%uint63, 39%uint63); (46%uint63, 30%uint63); (62%uint63, 39%uint63); (48%uint63, 30%uint63); (62%uint63, 39%uint63); (51%uint63, 30%uint63); (52%uint63, 30%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (52%uint63, 30%uint63); (23%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (6%uint63, 14%uint63); (54%uint63, 30%uint63); (6%uint63, 14%uint63); (6%uint63, 14%uint63); (7%uint63, 41%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 14%uint63); (8%uint63, 15%uint63); (6%uint63, 16%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (10%uint63, 15%uint63); (32%uint63, 17%uint63); (11%uint63, 15%uint63); (33%uint63, 18%uint63); (34%uint63, 19%uint63); (35%uint63, 20%uint63); (36%uint63, 21%uint63); (37%uint63, 14%uint63); (38%uint63, 14%uint63); (8%uint63, 24%uint63); (8%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 29%uint63); (8%uint63, 30%uint63); (8%uint63, 31%uint63); (12%uint63, 15%uint63); (13%uint63, 15%uint63); (47%uint63, 14%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (54%uint63, 14%uint63); (57%uint63, 14%uint63); (61%uint63, 14%uint63); (62%uint63, 14%uint63); (63%uint63, 14%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (25%uint63, 16%uint63); (26%uint63, 16%uint63); (36%uint63, 41%uint63); (36%uint63, 42%uint63); (8%uint63, 43%uint63); (8%uint63, 43%uint63); (63%uint63, 14%uint63); (36%uint63, 42%uint63); (48%uint63, 21%uint63); (5%uint63, 49%uint63); (46%uint63, 16%uint63); (5%uint63, 9%uint63); (39%uint63, 15%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (5%uint63, 55%uint63); (5%uint63, 9%uint63); (52%uint63, 16%uint63); (40%uint63, 15%uint63); (5%uint63, 58%uint63); (56%uint63, 16%uint63); (44%uint63, 15%uint63); (5%uint63, 58%uint63); (5%uint63, 58%uint63); (59%uint63, 16%uint63); (60%uint63, 16%uint63); (60%uint63, 16%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (38%uint63, 5%uint63); (39%uint63, 7%uint63); (6%uint63, 25%uint63); (40%uint63, 17%uint63); (43%uint63, 8%uint63); (41%uint63, 23%uint63); (42%uint63, 24%uint63); (49%uint63, 11%uint63); (50%uint63, 14%uint63); (44%uint63, 29%uint63); (51%uint63, 15%uint63); (52%uint63, 16%uint63); (45%uint63, 30%uint63); (46%uint63, 31%uint63); (47%uint63, 32%uint63); (55%uint63, 26%uint63); (48%uint63, 36%uint63); (48%uint63, 36%uint63); (53%uint63, 18%uint63); (54%uint63, 19%uint63); (54%uint63, 19%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (9%uint63, 25%uint63); (10%uint63, 25%uint63); (12%uint63, 25%uint63); (13%uint63, 25%uint63); (57%uint63, 33%uint63); (57%uint63, 34%uint63); (57%uint63, 35%uint63); (57%uint63, 37%uint63); (20%uint63, 25%uint63); (21%uint63, 25%uint63); (22%uint63, 25%uint63); (57%uint63, 37%uint63); (22%uint63, 25%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (38%uint63, 5%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (39%uint63, 7%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (43%uint63, 58%uint63); (43%uint63, 60%uint63); (43%uint63, 63%uint63); (42%uint63, 59%uint63); (57%uint63, 28%uint63); (42%uint63, 61%uint63); (57%uint63, 28%uint63); (57%uint63, 28%uint63); (42%uint63, 62%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (18%uint63, 7%uint63); (20%uint63, 8%uint63); (21%uint63, 9%uint63); (22%uint63, 10%uint63); (22%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 19%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (34%uint63, 30%uint63); (11%uint63, 27%uint63); (35%uint63, 31%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (50%uint63, 38%uint63); (54%uint63, 39%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (54%uint63, 63%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (46%uint63, 40%uint63); (52%uint63, 45%uint63); (11%uint63, 36%uint63); (11%uint63, 37%uint63); (48%uint63, 42%uint63); (49%uint63, 43%uint63); (13%uint63, 41%uint63); (13%uint63, 47%uint63); (15%uint63, 44%uint63); (52%uint63, 45%uint63); (13%uint63, 57%uint63); (13%uint63, 58%uint63); (16%uint63, 6%uint63); (15%uint63, 51%uint63); (11%uint63, 60%uint63); (52%uint63, 45%uint63); (11%uint63, 55%uint63); (11%uint63, 56%uint63); (11%uint63, 53%uint63); (16%uint63, 6%uint63); (11%uint63, 61%uint63); (49%uint63, 43%uint63); (11%uint63, 59%uint63); (49%uint63, 43%uint63); (49%uint63, 43%uint63); (52%uint63, 45%uint63); (52%uint63, 45%uint63); (49%uint63, 43%uint63); (54%uint63, 39%uint63); (54%uint63, 39%uint63); (20%uint63, 8%uint63); (13%uint63, 47%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (21%uint63, 9%uint63); (22%uint63, 10%uint63); (22%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 20%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (33%uint63, 30%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (34%uint63, 31%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (43%uint63, 38%uint63); (55%uint63, 39%uint63); (55%uint63, 62%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (13%uint63, 32%uint63); (13%uint63, 35%uint63); (56%uint63, 42%uint63); (11%uint63, 36%uint63); (11%uint63, 37%uint63); (59%uint63, 51%uint63); (53%uint63, 48%uint63); (54%uint63, 49%uint63); (13%uint63, 41%uint63); (13%uint63, 47%uint63); (16%uint63, 6%uint63); (59%uint63, 51%uint63); (15%uint63, 40%uint63); (11%uint63, 60%uint63); (16%uint63, 6%uint63); (54%uint63, 49%uint63); (54%uint63, 49%uint63); (59%uint63, 51%uint63); (13%uint63, 57%uint63); (13%uint63, 58%uint63); (55%uint63, 39%uint63); (15%uint63, 44%uint63); (55%uint63, 39%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 61%uint63); (11%uint63, 50%uint63); (59%uint63, 51%uint63); (59%uint63, 51%uint63); (11%uint63, 52%uint63); (54%uint63, 49%uint63); (54%uint63, 49%uint63); (13%uint63, 47%uint63); (13%uint63, 47%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (21%uint63, 3%uint63); (22%uint63, 4%uint63); (45%uint63, 9%uint63); (18%uint63, 10%uint63); (19%uint63, 12%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (52%uint63, 11%uint63); (21%uint63, 17%uint63); (52%uint63, 20%uint63); (21%uint63, 23%uint63); (43%uint63, 27%uint63); (44%uint63, 28%uint63); (37%uint63, 29%uint63); (38%uint63, 30%uint63); (48%uint63, 31%uint63); (7%uint63, 13%uint63); (7%uint63, 14%uint63); (52%uint63, 24%uint63); (7%uint63, 15%uint63); (7%uint63, 16%uint63); (53%uint63, 39%uint63); (52%uint63, 34%uint63); (44%uint63, 56%uint63); (44%uint63, 57%uint63); (21%uint63, 49%uint63); (21%uint63, 50%uint63); (21%uint63, 46%uint63); (21%uint63, 47%uint63); (45%uint63, 42%uint63); (44%uint63, 60%uint63); (44%uint63, 61%uint63); (52%uint63, 51%uint63); (38%uint63, 30%uint63); (38%uint63, 58%uint63); (7%uint63, 25%uint63); (7%uint63, 26%uint63); (45%uint63, 54%uint63); (38%uint63, 30%uint63); (38%uint63, 58%uint63); (52%uint63, 11%uint63); (7%uint63, 32%uint63); (7%uint63, 33%uint63); (7%uint63, 36%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (7%uint63, 35%uint63); (53%uint63, 39%uint63); (53%uint63, 39%uint63); (52%uint63, 51%uint63); (7%uint63, 41%uint63); (7%uint63, 40%uint63); (52%uint63, 11%uint63); (44%uint63, 57%uint63); (21%uint63, 50%uint63); (21%uint63, 50%uint63); (21%uint63, 47%uint63); (44%uint63, 57%uint63); (21%uint63, 50%uint63); (21%uint63, 50%uint63); (44%uint63, 61%uint63); (44%uint63, 61%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (21%uint63, 3%uint63); (22%uint63, 4%uint63); (38%uint63, 9%uint63); (19%uint63, 10%uint63); (20%uint63, 11%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (48%uint63, 12%uint63); (21%uint63, 17%uint63); (21%uint63, 18%uint63); (48%uint63, 23%uint63); (39%uint63, 27%uint63); (41%uint63, 28%uint63); (49%uint63, 25%uint63); (50%uint63, 26%uint63); (51%uint63, 30%uint63); (53%uint63, 40%uint63); (7%uint63, 15%uint63); (7%uint63, 16%uint63); (7%uint63, 13%uint63); (7%uint63, 14%uint63); (48%uint63, 24%uint63); (48%uint63, 36%uint63); (21%uint63, 43%uint63); (21%uint63, 44%uint63); (21%uint63, 42%uint63); (21%uint63, 47%uint63); (41%uint63, 57%uint63); (38%uint63, 46%uint63); (50%uint63, 58%uint63); (50%uint63, 59%uint63); (41%uint63, 62%uint63); (50%uint63, 55%uint63); (50%uint63, 56%uint63); (48%uint63, 52%uint63); (41%uint63, 28%uint63); (7%uint63, 29%uint63); (7%uint63, 34%uint63); (38%uint63, 54%uint63); (7%uint63, 35%uint63); (53%uint63, 40%uint63); (53%uint63, 40%uint63); (53%uint63, 40%uint63); (41%uint63, 28%uint63); (48%uint63, 12%uint63); (53%uint63, 40%uint63); (7%uint63, 33%uint63); (7%uint63, 31%uint63); (7%uint63, 32%uint63); (7%uint63, 37%uint63); (48%uint63, 52%uint63); (7%uint63, 45%uint63); (48%uint63, 12%uint63); (21%uint63, 44%uint63); (21%uint63, 44%uint63); (21%uint63, 47%uint63); (21%uint63, 44%uint63); (21%uint63, 44%uint63); (50%uint63, 56%uint63); (50%uint63, 59%uint63); (21%uint63, 47%uint63); (50%uint63, 59%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 21%uint63); (3%uint63, 29%uint63); (3%uint63, 30%uint63); (3%uint63, 31%uint63); (3%uint63, 32%uint63); (3%uint63, 33%uint63); (3%uint63, 34%uint63); (3%uint63, 35%uint63); (3%uint63, 36%uint63); (3%uint63, 37%uint63); (3%uint63, 37%uint63); (6%uint63, 22%uint63); (7%uint63, 23%uint63); (8%uint63, 24%uint63); (9%uint63, 25%uint63); (10%uint63, 26%uint63); (11%uint63, 27%uint63); (12%uint63, 28%uint63); (12%uint63, 28%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (5%uint63, 21%uint63); (56%uint63, 13%uint63); (57%uint63, 14%uint63); (58%uint63, 15%uint63); (59%uint63, 16%uint63); (60%uint63, 17%uint63); (61%uint63, 18%uint63); (62%uint63, 19%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (3%uint63, 36%uint63); (3%uint63, 36%uint63); (57%uint63, 50%uint63); (57%uint63, 51%uint63); (57%uint63, 52%uint63); (57%uint63, 53%uint63); (57%uint63, 54%uint63); (57%uint63, 55%uint63); (57%uint63, 55%uint63); (38%uint63, 26%uint63); (39%uint63, 26%uint63); (39%uint63, 26%uint63); (7%uint63, 23%uint63); (7%uint63, 23%uint63); (7%uint63, 23%uint63); (7%uint63, 23%uint63); (7%uint63, 23%uint63); (7%uint63, 23%uint63); (3%uint63, 40%uint63); (3%uint63, 41%uint63); (3%uint63, 42%uint63); (3%uint63, 43%uint63); (3%uint63, 44%uint63); (3%uint63, 45%uint63); (3%uint63, 46%uint63); (3%uint63, 46%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_032_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_0LE0RG_1LC1RE_0RD0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0RF_0RE0LG_1RC1LE_0LD0RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_1LE0RG_0RC0LF_1LC0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0RF_1RE0LG_0LC0RF_1RC0RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LF_0RE1LF_1RF1LA_1LD1RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RF_0LE1RF_1LF1RA_1RD1LG_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LF_0RE1LF_1RF1LA_1LD1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RF_0LE1RF_1LF1RA_1RD1LG_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RF_0LE1LD_1LA1LF_0RG0LE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1LF_0RE1RD_1RA1RF_0LG0RE_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RF_0LE1LD_1LA1LF_1RG0LE_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1LF_0RE1RD_1RA1RF_1LG0RE_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RE_1LE1LD_0RF0LD_---1RG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LE_1RE1RD_0LF0RD_---1LG_1LA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1LF_1RE0RE_0LC0LG_1LA1LC_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1RF_1LE0LE_0RC0RG_1RA1RC_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_08 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LA1RE_1LE0RF_1LA0LD_1LD1RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LD_1RA1LE_1RE0LF_1RA0RD_1RD1LG_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_09 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD0RG_1LA0LF_---1LF_1LG1LD_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD0LG_1RA0RF_---1RF_1RG1RD_0RA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_10 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD1RA_1LE0LD_0LA1LF_0LD0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD1LA_1RE0RD_0RA1RF_0RD0LG_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_11 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RG_1LE1LD_0RF0LD_---1LB_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RA1LC_1RD0LG_1RE1RD_0LF0RD_---1RB_1LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_12 : ~halts (TM_from_str "1RB0RB_1LB0RC_1RE0LD_1LC1LG_---1RF_1RD0RD_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RB0LC_1LE0RD_1RC1RG_---1LF_1LD0LD_1LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_13 : ~halts (TM_from_str "1RB0RB_1LC0LC_0LD0LC_1RE1LC_0RE1RF_0RA0RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RC_0RD0RC_1LE1RC_0LE1LF_0LA0LG_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_14 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LA0LB_0LA1RE_0RF---_0RD1RG_1LF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RD_1RA0RB_0RA1LE_0LF---_0LD1LG_1RF1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_15 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LA0LB_0LA1RE_0RF---_0RD1RG_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RD_1RA0RB_0RA1LE_0LF---_0LD1LG_1LD0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_16 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LA0LB_0LA1RE_0RF---_0RD1RG_1RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RD_1RA0RB_0RA1LE_0LF---_0LD1LG_1LD1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_17 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE0LD_1LA0RA_1LB1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE0RD_1RA0LA_1RB1LF_0LA0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_18 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RC0LD_1RE0LB_1RF---_1RA1RG_0RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_0LC0RD_1LE0RB_1LF---_1LA1LG_0LF0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_19 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RC0LD_1RE1LF_1RA0RD_0LD0LE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_0LC0RD_1LE1RF_1LA0LD_0RD0RE_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_20 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RC0LD_1RE1LF_1RA0RD_0LD0LE_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_0LC0RD_1LE1RF_1LA0LD_0RD0RE_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_21 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RC0LD_1RE1LF_1RA0RD_1RG0LE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_0LC0RD_1LE1RF_1LA0LD_1LG0RE_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_22 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD0LB_0RE0LE_0LA1RF_1RA---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD0RB_0LE0RE_0RA1LF_1LA---_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_23 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD0LB_1RE0LE_1LC1RF_1RA---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD0RB_1LE0RE_1RC1LF_1LA---_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_24 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LB0LD_0LE0LD_1RE0RF_0RB0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LA_0RB0RD_0RE0RD_1LE0LF_0LB0LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_25 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LB_1RE0LC_1RF0RE_0RG1RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD0RB_1LE0RC_1LF0LE_0LG1LA_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_26 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LB_1RE0LC_1RF0RE_1RG1RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD0RB_1LE0RC_1LF0LE_1LG1LA_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_27 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LB_1RE0LC_1RF0RE_1RG1RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD0RB_1LE0RC_1LF0LE_1LG1LA_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_032_28 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD0LB_1RA1LB_1RA1RF_1RG1LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD0RB_1LA1RB_1LA1LF_1LG1RC_---1LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_29 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1RA_1LE1LD_0LA0RF_0RG1RC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD1LA_1RE1RD_0RA0LF_0LG1LC_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_30 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LA0LD_0LB0LC_0RA0RF_0LF0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RA0RD_0RB0RC_0LA0LF_0RF0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_31 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0LD_0LE0RE_1RA0LC_0LG1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0RD_0RE0LE_1LA0RC_0RG1LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_32 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LB_0RE1LB_1RF1LC_---1RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RB_0LE1RB_1LF1RC_---1LG_1LA1LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_032_33 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LB_1RE1LB_1RF1LC_---1RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RB_1LE1RB_1LF1RC_---1LG_1LA1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_032_34 : ~halts (TM_from_str "1RB0RB_1LC1LD_1RF1RD_0LF0RE_0RC0LD_0LB0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RD_1LF1LD_0RF0LE_0LC0RD_0RB0LG_1LA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_35 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LD0LB_0RE0LA_1RF1RC_---0RG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RE_1RD0RB_0LE0RA_1LF1LC_---0LG_0LA0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_36 : ~halts (TM_from_str "1RB0RB_1LC1LE_1RD0LB_---0RA_0LG0RF_0RD1RG_1LB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RE_1LD0RB_---0LA_0RG0LF_0LD1LG_1RB1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_37 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LD0LB_1RE0RA_1RG0RF_1LB0RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RD0RB_1LE0LA_1LG0LF_1RB0LE_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_38 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD0LB_---1RE_1RA1RC_1LG1LB_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RF_1LD0RB_---1LE_1LA1LC_1RG1RB_0RA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_39 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD1LB_0RF0RE_1RA0RD_1RG1LE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RF_1LD1RB_0LF0LE_1LA0LD_1LG1RE_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_40 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RF0RD_1LF0RE_0LD---_0LB1RA_0RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1RG_1LF0LD_1RF0LE_0RD---_0RB1LA_0LC0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_41 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE1RD_---0RC_1LA0LF_1LG0LE_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE1LD_---0LC_1RA0RF_1RG0RE_0LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_42 : ~halts (TM_from_str "1RB0RB_1LC1RB_---0LD_1LA1LE_1LD1LF_0RC0RG_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LB_---0RD_1RA1RE_1RD1RF_0LC0LG_0LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_43 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LA0LB_1LE0RE_0RF0LC_1RG1RC_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LD_1RA0RB_1RE0LE_0LF0RC_1LG1LC_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_44 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RA1LC_1RB0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LD_1LA1RC_1LB0RE_1LF1RE_0LG1RD_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_45 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_0RE0LD_0LC0RF_---1RG_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_0LE0RD_0RC0LF_---1LG_0LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_46 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_0RE0LD_0LC1RF_---1LA_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_0LE0RD_0RC1LF_---1RA_0LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_47 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1LD_1RE1LB_1RF0RE_1LD0LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD1RD_1LE1RB_1LF0LE_1RD0RF_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_48 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RF0LD_0LE0RD_1RC0LA_1RB0LG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1RC1LG_0LF0RD_0RE0LD_1LC0RA_1LB0RG_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_49 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0RE_1LE0RG_0LF0LE_0LA0LD_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC---_0LD0LE_1RE0LG_0RF0RE_0RA0RD_1RF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_50 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0LE_1RE0RG_1LC1LF_0LA0LD_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0RE_1LE0LG_1RC1RF_0RA0RD_1LF0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_51 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_0LG0LC_0LF1RA_0LG---_0RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_0RG0RC_0RF1LA_0RG---_0LA1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_52 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_1RF1LE_---1LF_0LG0RA_1LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_1LF1RE_---1RF_0RG0LA_1RA1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_53 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RE_1LF1LC_---1RA_1RA0LG_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LE_1RF1RC_---1LA_1LA0RG_1RC1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_54 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1RG_1RA0LE_1LF0RA_0LC0RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1LG_1LA0RE_1RF0LA_0RC0LC_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_55 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0RE_0LF0LC_0LD1RA_0RA1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD0LE_0RF0RC_0RD1LA_0LA1RC_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_56 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD1LE_1RG0LC_0LF0LB_1RA0RC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD1RE_1LG0RC_0RF0RB_1LA0LC_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_57 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0LE_1RF0LC_0LD1RG_1RA0RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0RE_1LF0RC_0RD1LG_1LA0LG_1RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_58 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RA_1RF0LE_1LC0LC_1RG1RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LA_1LF0RE_1RC0RC_1LG1LD_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_59 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RC_1RG0LE_1LD1RF_0LD---_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LC_1LG0RE_1RD1LF_0RD---_1LA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_60 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RD_1RA0LE_0LC0RF_0LG0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LD_1LA0RE_0RC0LF_0RG0LG_1RC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_61 : ~halts (TM_from_str "1RB0RB_1RC0RF_0LC0LD_---1LE_0LF0RG_1RA1RG_1LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_0RC0RD_---1RE_0RF0LG_1LA1LG_1RD1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_62 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0RG_0LE0RE_1LA1LC_1RB0LE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD0LG_0RE0LE_1RA1RC_1LB0RE_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_63 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0RG_0LE1LD_1LA1LC_1RB0LE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD0LG_0RE1RD_1RA1RC_1LB0RE_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_64 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RG_0LE0RE_1LA1LC_1RB0LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LG_0RE0LE_1RA1RC_1LB0RE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_65 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RG_0LE1LD_1LA1LC_1RB0LE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LG_0RE1RD_1RA1RC_1LB0RE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_66 : ~halts (TM_from_str "1RB0RB_1RC0RF_1RD1RA_1LE1RG_1LF1LB_0LA0LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC0LF_1LD1LA_1RE1LG_1RF1RB_0RA0RE_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_67 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0RA_1RF0LE_0LC1LC_1RG1RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD0LA_1LF0RE_0RC1RC_1LG1LD_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_68 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LE_1LB1RF_1RC1LC_0RG0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RE_1RB1LF_1LC1RC_0LG0LF_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_69 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RF_1LE1LD_0LA0LB_0RG1RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LF_1RE1RD_0RA0RB_0LG1LA_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_70 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1RF_0LA0LE_1LB1LD_1RA1RG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1LF_0RA0RE_1RB1RD_1LA1LG_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_71 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0LC_0RE0LA_1RF---_1LB1RB_0LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0RC_0LE0RA_1LF---_1RB1LB_0RB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_72 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD1RF_0LE1LD_1LA0LA_0RG0LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD1LF_0RE1RD_1RA0RA_0LG0RE_---1LA") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_73 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD1RF_0LE1LD_1LA0LA_1RG0LE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD1LF_0RE1RD_1RA0RA_1LG0RE_---1RA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_74 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RE_---1LE_1RG0LF_1LA1LE_1RD1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LE_---1RE_1LG0RF_1RA1RE_1LD1RG") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_75 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RE_1LA1LE_1RF0LD_1RG1LF_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LE_1RA1RE_1LF0RD_1LG1RF_---1RE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_76 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_1RE1LD_---1LF_1RD0LG_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LF_1LE1RD_---1RF_1LD0RG_1RA1RF") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_77 : ~halts (TM_from_str "1RB0RB_1RC1RE_1LD1LC_0LE0LD_1RF0RA_1RD0RG_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_1LC1LE_1RD1RC_0RE0RD_1LF0LA_1LD0LG_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_78 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RA_1RE1LG_0RA0RF_1RG0LA_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LA_1LE1RG_0LA0LF_1LG0RA_1RD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_79 : ~halts (TM_from_str "1RB0RC_0LA0RA_0RD---_1RE0LE_1LF1RB_1LD0LG_0LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA0LA_0LD---_1LE0RE_1RF1LB_1RD0RG_0RE0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_80 : ~halts (TM_from_str "1RB0RC_0LA0RC_1LD0RD_1LE0RF_1LF0LD_1RG0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA0LC_1RD0LD_1RE0LF_1RF0RD_1LG0RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_81 : ~halts (TM_from_str "1RB0RC_0LA0RF_0LD1RG_1LE0LB_1LA0LD_0RA1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA0LF_0RD1LG_1RE0RB_1RA0RD_0LA1LA_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_82 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1RG_1LE1LB_1RF1LG_---1RA_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1LG_1RE1RB_1LF1RG_---1LA_0LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_032_83 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD---_1RE1RA_1LF0RB_1RA0LG_1LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD---_1LE1LA_1RF0LB_1LA0RG_1RB0RE") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_84 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LF_0RE1RA_1RF1LE_1RG0LB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RF_0LE1LA_1LF1RE_1LG0RB_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_85 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0LD_1RE1LC_0RG0RF_1RC0LA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA1LA_1RD0RD_1LE1RC_0LG0LF_1LC0RA_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_86 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE0LE_1RG1LF_0LE0LG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE0RE_1LG1RF_0RE0RG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_87 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD0LD_1RE1LC_0RG0RF_1RC0LA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RA1LG_1RD0RD_1LE1RC_0LG0LF_1LC0RA_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_88 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RE1LD_0LB1LA_1RF0RG_1RA0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0RE_1LE1RD_0RB1RA_1LF0LG_1LA0RC_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_89 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_1RE---_1LF1RC_0LC0LG_1LB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LA0LD_1LE---_1RF1LC_0RC0RG_1RB0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_90 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0LB_0RE0RG_1LE1RC_0RG1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LD0RB_0LE0LG_1RE1LC_0LG1RB_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_91 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LE1RD_0RB---_0LA0LF_1RA0LG_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LF_1RE1LD_0LB---_0RA0RF_1LA0RG_0RB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_92 : ~halts (TM_from_str "1RB0RC_0LC0RG_---1RD_1RE0LE_1LF1LE_0RG1LG_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_---1LD_1LE0RE_1RF1RE_0LG1RG_1LA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_93 : ~halts (TM_from_str "1RB0RC_0LC0RG_---1RD_1RE0RE_1LF1LA_1RC0LE_1LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_---1LD_1LE0LE_1RF1RA_1LC0RE_1RG0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_94 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LA0RD_1RE---_1LF0LF_1LB0LE_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_1RA0LD_1LE---_1RF0RF_1RB0RE_1LB1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_95 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LG0RD_1RE---_1LF0LF_1LB0LE_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_1RG0LD_1LE---_1RF0RF_1RB0RE_1LB1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_032_96 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RC1RD_1LE0RA_1RG0LF_1LD1LF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LC1LD_1RE0LA_1LG0RF_1RD1RF_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_97 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LB_1RE0LD_0RF0LA_1RG---_1LC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1RB_1LE0RD_0LF0RA_1LG---_1RC1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_032_98 : ~halts (TM_from_str "1RB0RC_0LC1LD_1LF0RD_1LE0RF_0LB1LA_1RG1RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1RD_1RF0LD_1RE0LF_0RB1RA_1LG1LA_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_032_99 : ~halts (TM_from_str "1RB0RC_0LC1LD_1LF0RD_1LE0RF_0LB1RA_1RG1RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LC_0RC1RD_1RF0LD_1RE0LF_0RB1LA_1LG1LA_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
