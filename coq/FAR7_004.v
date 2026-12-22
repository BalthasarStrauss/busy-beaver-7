(* FAR7_004.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 4/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 5%uint63); (11%uint63, 7%uint63); (12%uint63, 8%uint63); (39%uint63, 2%uint63); (17%uint63, 29%uint63); (49%uint63, 3%uint63); (26%uint63, 37%uint63); (27%uint63, 38%uint63); (22%uint63, 14%uint63); (23%uint63, 18%uint63); (49%uint63, 9%uint63); (49%uint63, 10%uint63); (31%uint63, 16%uint63); (63%uint63, 38%uint63); (41%uint63, 40%uint63); (53%uint63, 60%uint63); (49%uint63, 13%uint63); (63%uint63, 38%uint63); (42%uint63, 24%uint63); (43%uint63, 25%uint63); (44%uint63, 45%uint63); (49%uint63, 15%uint63); (49%uint63, 21%uint63); (53%uint63, 60%uint63); (53%uint63, 60%uint63); (49%uint63, 19%uint63); (49%uint63, 20%uint63); (62%uint63, 35%uint63); (17%uint63, 29%uint63); (43%uint63, 61%uint63); (49%uint63, 28%uint63); (62%uint63, 50%uint63); (62%uint63, 51%uint63); (44%uint63, 45%uint63); (63%uint63, 38%uint63); (44%uint63, 45%uint63); (17%uint63, 29%uint63); (17%uint63, 29%uint63); (39%uint63, 2%uint63); (63%uint63, 38%uint63); (49%uint63, 34%uint63); (49%uint63, 32%uint63); (49%uint63, 33%uint63); (49%uint63, 36%uint63); (63%uint63, 38%uint63); (62%uint63, 51%uint63); (43%uint63, 61%uint63); (44%uint63, 45%uint63); (39%uint63, 2%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (53%uint63, 60%uint63); (49%uint63, 30%uint63); (43%uint63, 61%uint63); (43%uint63, 52%uint63); (53%uint63, 60%uint63); (43%uint63, 56%uint63); (44%uint63, 45%uint63); (44%uint63, 45%uint63); (17%uint63, 29%uint63); (53%uint63, 60%uint63); (49%uint63, 48%uint63); (49%uint63, 55%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (19%uint63, 3%uint63); (19%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (14%uint63, 9%uint63); (17%uint63, 11%uint63); (19%uint63, 30%uint63); (23%uint63, 12%uint63); (21%uint63, 16%uint63); (25%uint63, 13%uint63); (19%uint63, 27%uint63); (19%uint63, 31%uint63); (4%uint63, 34%uint63); (29%uint63, 22%uint63); (41%uint63, 20%uint63); (4%uint63, 35%uint63); (33%uint63, 26%uint63); (4%uint63, 10%uint63); (19%uint63, 39%uint63); (4%uint63, 40%uint63); (52%uint63, 28%uint63); (4%uint63, 15%uint63); (44%uint63, 36%uint63); (4%uint63, 18%uint63); (54%uint63, 32%uint63); (19%uint63, 30%uint63); (19%uint63, 50%uint63); (4%uint63, 45%uint63); (19%uint63, 42%uint63); (19%uint63, 30%uint63); (19%uint63, 51%uint63); (4%uint63, 49%uint63); (17%uint63, 61%uint63); (17%uint63, 62%uint63); (59%uint63, 43%uint63); (55%uint63, 46%uint63); (57%uint63, 47%uint63); (19%uint63, 30%uint63); (17%uint63, 63%uint63); (4%uint63, 24%uint63); (19%uint63, 56%uint63); (19%uint63, 58%uint63); (4%uint63, 60%uint63); (17%uint63, 63%uint63); (59%uint63, 53%uint63); (59%uint63, 53%uint63); (57%uint63, 47%uint63); (17%uint63, 63%uint63); (19%uint63, 30%uint63); (19%uint63, 30%uint63); (4%uint63, 37%uint63); (19%uint63, 58%uint63); (4%uint63, 38%uint63); (4%uint63, 60%uint63); (19%uint63, 56%uint63); (4%uint63, 60%uint63); (19%uint63, 30%uint63); (4%uint63, 48%uint63); (17%uint63, 63%uint63); (25%uint63, 13%uint63); (25%uint63, 13%uint63); (25%uint63, 13%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (29%uint63, 7%uint63); (49%uint63, 8%uint63); (49%uint63, 9%uint63); (49%uint63, 10%uint63); (49%uint63, 10%uint63); (11%uint63, 17%uint63); (11%uint63, 18%uint63); (11%uint63, 19%uint63); (11%uint63, 20%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (12%uint63, 23%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (12%uint63, 28%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (11%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (12%uint63, 46%uint63); (15%uint63, 47%uint63); (15%uint63, 48%uint63); (15%uint63, 50%uint63); (15%uint63, 56%uint63); (15%uint63, 57%uint63); (15%uint63, 57%uint63); (49%uint63, 54%uint63); (49%uint63, 55%uint63); (49%uint63, 55%uint63); (13%uint63, 59%uint63); (16%uint63, 51%uint63); (16%uint63, 52%uint63); (11%uint63, 60%uint63); (16%uint63, 53%uint63); (61%uint63, 43%uint63); (62%uint63, 44%uint63); (63%uint63, 45%uint63); (49%uint63, 9%uint63); (49%uint63, 9%uint63); (16%uint63, 58%uint63); (16%uint63, 58%uint63); (63%uint63, 45%uint63); (14%uint63, 42%uint63); (12%uint63, 46%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63); (11%uint63, 36%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (16%uint63, 2%uint63); (18%uint63, 3%uint63); (18%uint63, 4%uint63); (18%uint63, 5%uint63); (18%uint63, 6%uint63); (18%uint63, 7%uint63); (18%uint63, 8%uint63); (18%uint63, 9%uint63); (18%uint63, 10%uint63); (18%uint63, 10%uint63); (23%uint63, 24%uint63); (28%uint63, 27%uint63); (30%uint63, 31%uint63); (14%uint63, 17%uint63); (34%uint63, 37%uint63); (14%uint63, 22%uint63); (16%uint63, 11%uint63); (14%uint63, 25%uint63); (42%uint63, 50%uint63); (43%uint63, 51%uint63); (48%uint63, 53%uint63); (16%uint63, 12%uint63); (14%uint63, 29%uint63); (18%uint63, 33%uint63); (16%uint63, 13%uint63); (48%uint63, 53%uint63); (18%uint63, 40%uint63); (14%uint63, 36%uint63); (16%uint63, 15%uint63); (14%uint63, 38%uint63); (18%uint63, 45%uint63); (18%uint63, 35%uint63); (18%uint63, 32%uint63); (14%uint63, 47%uint63); (18%uint63, 41%uint63); (16%uint63, 19%uint63); (18%uint63, 58%uint63); (16%uint63, 20%uint63); (18%uint63, 44%uint63); (18%uint63, 39%uint63); (18%uint63, 60%uint63); (14%uint63, 56%uint63); (14%uint63, 57%uint63); (18%uint63, 52%uint63); (18%uint63, 46%uint63); (18%uint63, 49%uint63); (16%uint63, 21%uint63); (14%uint63, 57%uint63); (18%uint63, 55%uint63); (18%uint63, 62%uint63); (18%uint63, 63%uint63); (18%uint63, 60%uint63); (18%uint63, 63%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (16%uint63, 26%uint63); (16%uint63, 26%uint63); (18%uint63, 54%uint63); (18%uint63, 55%uint63); (18%uint63, 9%uint63); (18%uint63, 59%uint63); (18%uint63, 61%uint63); (18%uint63, 61%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (14%uint63, 3%uint63); (53%uint63, 4%uint63); (53%uint63, 5%uint63); (53%uint63, 6%uint63); (53%uint63, 7%uint63); (53%uint63, 8%uint63); (53%uint63, 9%uint63); (53%uint63, 10%uint63); (53%uint63, 10%uint63); (25%uint63, 15%uint63); (20%uint63, 16%uint63); (26%uint63, 59%uint63); (27%uint63, 60%uint63); (13%uint63, 12%uint63); (54%uint63, 21%uint63); (22%uint63, 42%uint63); (23%uint63, 43%uint63); (24%uint63, 44%uint63); (41%uint63, 60%uint63); (53%uint63, 28%uint63); (48%uint63, 60%uint63); (49%uint63, 60%uint63); (50%uint63, 60%uint63); (25%uint63, 30%uint63); (25%uint63, 31%uint63); (25%uint63, 32%uint63); (53%uint63, 6%uint63); (33%uint63, 58%uint63); (13%uint63, 17%uint63); (13%uint63, 18%uint63); (13%uint63, 19%uint63); (50%uint63, 60%uint63); (37%uint63, 58%uint63); (38%uint63, 58%uint63); (38%uint63, 58%uint63); (50%uint63, 60%uint63); (50%uint63, 60%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (25%uint63, 57%uint63); (54%uint63, 45%uint63); (54%uint63, 46%uint63); (54%uint63, 47%uint63); (53%uint63, 28%uint63); (53%uint63, 28%uint63); (53%uint63, 28%uint63); (25%uint63, 61%uint63); (25%uint63, 62%uint63); (25%uint63, 63%uint63); (20%uint63, 39%uint63); (20%uint63, 40%uint63); (27%uint63, 60%uint63); (27%uint63, 60%uint63); (27%uint63, 60%uint63); (27%uint63, 60%uint63); (13%uint63, 29%uint63); (54%uint63, 47%uint63); (13%uint63, 51%uint63); (13%uint63, 52%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (22%uint63, 5%uint63); (8%uint63, 4%uint63); (9%uint63, 6%uint63); (7%uint63, 39%uint63); (10%uint63, 11%uint63); (24%uint63, 47%uint63); (26%uint63, 48%uint63); (28%uint63, 49%uint63); (30%uint63, 50%uint63); (12%uint63, 13%uint63); (32%uint63, 51%uint63); (14%uint63, 15%uint63); (34%uint63, 52%uint63); (16%uint63, 17%uint63); (37%uint63, 53%uint63); (18%uint63, 19%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (38%uint63, 54%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (7%uint63, 40%uint63); (22%uint63, 25%uint63); (7%uint63, 41%uint63); (22%uint63, 27%uint63); (7%uint63, 42%uint63); (22%uint63, 29%uint63); (7%uint63, 43%uint63); (22%uint63, 31%uint63); (7%uint63, 44%uint63); (22%uint63, 33%uint63); (7%uint63, 45%uint63); (22%uint63, 35%uint63); (7%uint63, 46%uint63); (7%uint63, 46%uint63); (22%uint63, 36%uint63); (22%uint63, 36%uint63); (8%uint63, 55%uint63); (8%uint63, 56%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (8%uint63, 61%uint63); (8%uint63, 61%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (9%uint63, 62%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (9%uint63, 63%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 22%uint63); (8%uint63, 23%uint63); (2%uint63, 7%uint63); (10%uint63, 24%uint63); (2%uint63, 9%uint63); (12%uint63, 25%uint63); (2%uint63, 11%uint63); (15%uint63, 26%uint63); (2%uint63, 13%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (2%uint63, 14%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (2%uint63, 17%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (37%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (8%uint63, 23%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (2%uint63, 58%uint63); (2%uint63, 13%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (48%uint63, 24%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (50%uint63, 24%uint63); (51%uint63, 24%uint63); (53%uint63, 24%uint63); (15%uint63, 26%uint63); (54%uint63, 24%uint63); (15%uint63, 26%uint63); (15%uint63, 26%uint63); (15%uint63, 26%uint63); (54%uint63, 24%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (20%uint63, 37%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (39%uint63, 3%uint63); (41%uint63, 4%uint63); (47%uint63, 7%uint63); (48%uint63, 8%uint63); (49%uint63, 9%uint63); (52%uint63, 10%uint63); (53%uint63, 11%uint63); (54%uint63, 12%uint63); (54%uint63, 12%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (50%uint63, 32%uint63); (5%uint63, 45%uint63); (55%uint63, 32%uint63); (5%uint63, 46%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (41%uint63, 38%uint63); (41%uint63, 40%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 60%uint63); (5%uint63, 57%uint63); (55%uint63, 32%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (5%uint63, 62%uint63); (61%uint63, 35%uint63); (49%uint63, 56%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (5%uint63, 28%uint63); (49%uint63, 56%uint63); (41%uint63, 51%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (32%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 26%uint63); (46%uint63, 31%uint63); (46%uint63, 33%uint63); (46%uint63, 39%uint63); (46%uint63, 54%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (48%uint63, 22%uint63); (60%uint63, 25%uint63); (52%uint63, 24%uint63); (62%uint63, 29%uint63); (14%uint63, 27%uint63); (55%uint63, 30%uint63); (15%uint63, 43%uint63); (15%uint63, 47%uint63); (14%uint63, 28%uint63); (62%uint63, 35%uint63); (55%uint63, 36%uint63); (58%uint63, 44%uint63); (55%uint63, 37%uint63); (15%uint63, 53%uint63); (14%uint63, 34%uint63); (62%uint63, 41%uint63); (62%uint63, 42%uint63); (15%uint63, 56%uint63); (55%uint63, 45%uint63); (15%uint63, 59%uint63); (14%uint63, 38%uint63); (14%uint63, 40%uint63); (16%uint63, 57%uint63); (48%uint63, 49%uint63); (62%uint63, 51%uint63); (58%uint63, 44%uint63); (16%uint63, 63%uint63); (46%uint63, 23%uint63); (60%uint63, 25%uint63); (15%uint63, 59%uint63); (14%uint63, 50%uint63); (46%uint63, 23%uint63); (16%uint63, 63%uint63); (55%uint63, 45%uint63); (46%uint63, 23%uint63); (16%uint63, 63%uint63); (17%uint63, 7%uint63); (58%uint63, 44%uint63); (16%uint63, 63%uint63); (46%uint63, 26%uint63); (55%uint63, 45%uint63); (46%uint63, 26%uint63); (17%uint63, 7%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 10%uint63); (8%uint63, 11%uint63); (6%uint63, 16%uint63); (5%uint63, 7%uint63); (5%uint63, 9%uint63); (12%uint63, 11%uint63); (34%uint63, 17%uint63); (13%uint63, 11%uint63); (29%uint63, 10%uint63); (30%uint63, 10%uint63); (35%uint63, 18%uint63); (36%uint63, 19%uint63); (37%uint63, 20%uint63); (38%uint63, 21%uint63); (8%uint63, 24%uint63); (8%uint63, 27%uint63); (8%uint63, 28%uint63); (8%uint63, 31%uint63); (8%uint63, 32%uint63); (8%uint63, 33%uint63); (14%uint63, 11%uint63); (15%uint63, 11%uint63); (49%uint63, 10%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (52%uint63, 10%uint63); (56%uint63, 10%uint63); (25%uint63, 16%uint63); (26%uint63, 16%uint63); (58%uint63, 10%uint63); (59%uint63, 10%uint63); (60%uint63, 10%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (5%uint63, 9%uint63); (38%uint63, 41%uint63); (38%uint63, 43%uint63); (8%uint63, 44%uint63); (38%uint63, 43%uint63); (8%uint63, 44%uint63); (60%uint63, 10%uint63); (5%uint63, 46%uint63); (39%uint63, 11%uint63); (5%uint63, 48%uint63); (40%uint63, 11%uint63); (45%uint63, 16%uint63); (5%uint63, 51%uint63); (42%uint63, 11%uint63); (47%uint63, 16%uint63); (42%uint63, 11%uint63); (5%uint63, 53%uint63); (5%uint63, 53%uint63); (50%uint63, 16%uint63); (62%uint63, 21%uint63); (54%uint63, 16%uint63); (55%uint63, 16%uint63); (55%uint63, 16%uint63); (62%uint63, 21%uint63); (5%uint63, 9%uint63); (62%uint63, 21%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_004_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LD_0LE0RB_0LF1LB_1RF0RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_0LD0RD_0RE0LB_0RF1RB_1LF0LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_01 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RF0LE_1LC0RF_0RB1RG_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1LF0RE_1RC0LF_0LB1LG_0RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_02 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RF_1LE0RG_0LF1LE_0LG1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LF_1RE0LG_0RF1RE_0RG1LF_1LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_03 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RF_1LE0RC_1LB0LD_0LB1RG_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LF_1RE0LC_1RB0RD_0RB1LG_1LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_04 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RB_1LE0RF_1LB0LE_0LG0RG_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LB_1RE0LF_1RB0RE_0RG0LG_0LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_1LF0RE_1RF0RB_0LG0LE_0LC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LA_1RF0LE_1LF0LB_0RG0RE_0RC1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0RE0LB_0LA1RA_0RG0RB_1RD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_0LE0RB_0RA1LA_0LG0LB_1LD1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1RE0LB_1RC0RA_0RG0RB_1RD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1LE0RB_1LC0LA_0LG0LB_1LD1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1LB_0LE0LB_1RE0RF_1RG1LE_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1RB_0RE0RB_1LE0LF_1LG1RE_1LB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_0LC0LE_0RF1LF_0RB0RG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_0RC0RE_0LF1RF_0LB0LG_1LE0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_0LC0LE_0RF1LF_0RB0RG_1RE1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_0RC0RE_0LF1RF_0LB0LG_1LE1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_0LG0LE_1LF0RG_0LB0RF_0RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_0RG0RE_1RF0LG_0RB0LF_0LA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LB0LE_0LB0RF_1RG0LA_0RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1RB0RE_0RB0LF_1LG0RA_0LE0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LB0LC_0RF1RG_0LC0RB_0LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LE_1RB0RC_0LF1LG_0RC0LB_0RF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1RG0LE_1LB0LF_1LD0RA_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_1LG0RE_1RB0RF_1RD0LA_0LC0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RF_0LF0LE_0LG1LD_0RB0RA_1RF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LF_0RF0RE_0RG1RD_0LB0LA_1LF1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_16 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LF0RE_0RC1RF_1LB0LC_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RF0LE_0LC1LF_1RB0RC_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_17 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RA_0LE0RG_0LF1LE_1LB0RA_0RB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LA_0RE0LG_0RF1RE_1RB0LA_0LB1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_18 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RA_1LB0LE_1RF0RB_1LG0RA_1LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LA_1RB0RE_1LF0LB_1RG0LA_1RE0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_19 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RF_1LE0RC_1LB0LE_0RG1RA_1RB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LF_1RE0LC_1RB0RE_0LG1LA_1LB1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_20 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RD_1RF1LE_1RC0LC_1LB0RG_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LD_1LF1RE_1LC0RC_1RB0LG_1LC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_21 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_1RB1RE_1LF0LC_1LB0LF_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LG_1LB1LE_1RF0RC_1RB0RF_0LC1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_22 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RA_1RE0RG_1RF0LC_1LG0LD_0LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LA_1LE0LG_1LF0RC_1RG0RD_0RB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_23 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RA_1RE0RG_1RF0LC_1LG0RD_0LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LA_1LE0LG_1LF0RC_1RG0LD_0RB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_24 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LE1LA_1LC0LF_1RG0LC_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1RE1RA_1RC0RF_1LG0RC_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_25 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1LD0RB_1LF0RG_0LB0LF_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1RD0LB_1RF0LG_0RB0RF_0LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_26 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_1RE0LC_1RA0LF_1RG0LE_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_1LE0RC_1LA0RF_1LG0RE_1LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_27 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LD_1LB0RA_0LF1LF_1RG0LB_0RG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RD_1RB0LA_0RF1RF_1LG0RB_0LG1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_28 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1RE0LC_1LB0LF_1LC0LD_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1LE0RC_1RB0RF_1RC0RD_1LG0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_29 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1RE1RA_1LF1LC_1RG0LB_0LF0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1LE1LA_1RF1RC_1LG0RB_0RF0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_30 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB1RA_0RE1LF_1RD0LG_1LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB1LA_0LE1RF_1LD0RG_1RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_31 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LE0LC_1LB0LD_0RB0RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LF_1RE0RC_1RB0RD_0LB0LG_1LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_32 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_0LB0LF_1LD1LE_0RE0RB_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_0RB0RF_1RD1RE_0LE0LB_1LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_33 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1LE0RC_0LB1LF_0LG0LD_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1RE0LC_0RB1RF_0RG0RD_0LE1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_34 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LB1LG_0LD1LF_0LE0LB_1RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RB1RG_0RD1RF_0RE0RB_1LB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_35 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LB1LG_0LD1LF_1RC0LB_0RF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1RB1RG_0RD1RF_1LC0RB_0LF0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_36 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LD1LF_0LE0RG_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LG_0RD1RF_0RE0LG_1LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_37 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LE0RA_1LG0LF_0LD1LE_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RE0LA_1RG0RF_0RD1RE_1LC0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_38 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LE0RB_1RF0LF_0RD1LB_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RE0LB_1LF0RF_0LD1RB_1LB0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_39 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RE_1LB1LD_1RA1RE_1RF0LG_0LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LE_1RB1RD_1LA1LE_1LF0RG_0RB0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_40 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LC_1RE0LG_0RF0RG_1LG0RA_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RC_1LE0RG_0LF0LG_1RG0LA_1RB0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_41 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_0LE1RG_1RF0LC_1LB1LD_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_0RE1LG_1LF0RC_1RB1RD_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_42 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1LE0RG_1LF0LB_0LG1LD_1RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1RE0LG_1RF0RB_0RG1RD_1LA1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_43 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE1RG_0LB0LB_1LC0LC_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1RE1LG_0RB0RB_1RC0RC_1RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_44 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE1RG_0LB0RF_1LC0LC_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1RE1LG_0RB0LF_1RC0RC_1RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_45 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE0RF_1LB0RF_0LG0LE_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1LE0LF_1RB0LF_0RG0RE_1RE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_46 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_1RE0RB_1LB0RA_1LG0LD_0LE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LB_1LE0LB_1RB0LA_1RG0RD_0RE1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_47 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_0LF0LC_0RB0RA_1RE1LG_0LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LE_0RF0RC_0LB0LA_1LE1RG_0RD0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_48 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_0LF0LC_0RB0RA_1RE1LG_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LE_0RF0RC_0LB0LA_1LE1RG_0RD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_49 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_1LB0LD_1LF1RA_0LC0RG_1LE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LE_1RB0RD_1RF1LA_0RC0LG_1RE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_50 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_0RD0LE_1LB0LC_0RG0LB_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_0LD0RE_1RB0RC_0LG0RB_0RA1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_51 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB0LE_1LF0LC_1RG1LB_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LB0RE_1RF0RC_1LG1RB_0LD0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_52 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LB_1RE1RA_1LF0RF_0RC0LG_1LF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RB_1LE1LA_1RF0LF_0LC0RG_1RF1RC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_53 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LC_0RE1RA_0LF1RE_1LG0RD_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RC_0LE1LA_0RF1LE_1RG0LD_1RB0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_54 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE0RG_1LE1LC_1LB0LB_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_0LE0LG_1RE1RC_1RB0RB_0LF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_55 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1LE1RA_1LG0LF_0RF1LG_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1RE1LA_1RG0RF_0LF1RG_1LD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_56 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LD_1LD1LE_1RG1LB_0LB0LE_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RD_1RD1RE_1LG1RB_0RB0RE_1LA0LG") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_57 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RG_1LE1RF_1LF0RA_0LB1LC_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LG_1RE1LF_1RF0LA_0RB1RC_0LA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_58 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_1RF1LE_1RC0LB_1LD1RA_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_1LF1RE_1LC0RB_1RD1LA_0RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_59 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1RF0LE_0LC1LC_0LG1RG_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1LF0RE_0RC1RC_0RG1LG_0LA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_60 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1RF0LE_0LC1LC_1LB1RG_0RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1LF0RE_0RC1RC_1RB1LG_0LA0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_61 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_1LB0LD_0RF0LC_0RC0RG_0LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LE_1RB0RD_0LF0RC_0LC0LG_0RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_62 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RE_0LF1LE_1RG0LD_1LE0LE_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LE_0RF1RE_1LG0RD_1RE0RE_1RB0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_63 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LG_1RE1RG_1LF0RB_1LC0LB_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RG_1LE1LG_1RF0LB_1RC0RB_1LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_64 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RB_1LE0RC_0LF0LD_0RA0LG_1RF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LB_1RE0LC_0RF0RD_0LA0RG_1LF0RE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_65 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1LE0LF_0LF0LD_1RA1LE_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1RE0RF_0RF0RD_1LA1RE_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_66 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE0LE_1LF1LG_1RC0LE_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1LE0RE_1RF1RG_1LC0RE_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_67 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE0LE_1LF1LG_1RC0RE_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1LE0RE_1RF1RG_1LC0LE_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_68 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RE_0LE1RC_1LF0RB_0LB0LG_1LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LE_0RE1LC_1RF0LB_0RB0RG_1RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_69 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1RE0LE_1LF1LG_1RC0LE_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LF_1LE0RE_1RF1RG_1LC0RE_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_70 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1RE0LE_1LF1LG_1RC0LE_1LC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LF_1LE0RE_1RF1RG_1LC0RE_1RC0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_71 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1RE0LE_1LF1LG_1RC0RE_0LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LF_1LE0RE_1RF1RG_1LC0LE_0RE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_72 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LE_1RG0LE_0LC0RF_0LD0RG_0RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RE_1LG0RE_0RC0LF_0RD0LG_0LE0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_73 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1RE0LB_1LF0LG_1RB0LE_1LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_1LE0RB_1RF0RG_1LB0RE_1RD1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_74 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RE_1LE1LC_1RB0LF_1LG0LG_0LB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LE_1RE1RC_1LB0RF_1RG0RG_0RB0RD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_75 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1LG_1RE0RG_1LF0RA_0LG0LF_1LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LB_1LD1RG_1LE0LG_1RF0LA_0RG0RF_1RC1LB") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_76 : ~halts (TM_from_str "1RB---_1RC0RC_0LD1LG_1RA0RE_1LF0RA_0LC0LE_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_0RD1RG_1LA0LE_1RF0LA_0RC0RE_0LD1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_77 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LG_1RE0LB_1RF0LF_1LC0RA_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_0LD0RG_1LE0RB_1LF0RF_1RC0LA_0RF0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_78 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LE_1RF0LC_0RF0RA_0RG0LG_0LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RE_1LF0RC_0LF0LA_0LG0RG_0RB1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_79 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LE_1RF0LC_0RF0RA_1RG0LG_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RE_1LF0RC_0LF0LA_1LG0RG_1RD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_80 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LB0LE_0LC0LD_0RB0RG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RB0RE_0RC0RD_0LB0LG_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_004_81 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_1RG1RE_0LG0RF_0RD0LE_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RE_1LG1LE_0RG0LF_0LD0RE_0RC0LA") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_82 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1LE0RB_0LF0LE_0LG1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1RE0LB_0RF0RE_0RG1LF_1LA0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_83 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RA_1LE1RG_0LF0LD_1LB1RD_0RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LA_1RE1LG_0RF0RD_1RB1LD_0LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_84 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_0LF0LE_0LC1LF_1RE0LE_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_0RF0RE_0RC1RF_1LE0RE_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_85 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RD_1RF0LE_0LC0LD_0RG1RA_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LD_1LF0RE_0RC0RD_0LG1LA_0LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_86 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0RB0LE_1LF0LB_1LB0LG_0LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LG_0LB0RE_1RF0RB_1RB0RG_0RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_87 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LF1LB_0RF1LC_0LG0LD_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LG_0RF1RB_0LF1RC_0RG0RD_0LA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_88 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LF1LB_0RF1LC_0LG0LD_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LG_0RF1RB_0LF1RC_0RG0RD_0LA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_89 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LD_1LE0RA_1RC0LF_1LG1LC_0LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RD_1RE0LA_1LC0RF_1RG1RC_0RE0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_90 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LD_0LB0RB_1RF1RA_1LG0LC_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1RD_0RB0LB_1LF1LA_1RG0RC_0RD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_91 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_1LE0RB_1RC0LF_1LC0LD_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LG_1RE0LB_1LC0RF_1RC0RD_0LA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_92 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LE_1LE1LD_1RB1LG_1RA0RG_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RE_1RE1RD_1LB1RG_1LA0LG_0RC0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_93 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LE_1LE1LD_0LF0RE_1RA0LG_0LF1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_0RD1RE_1RE1RD_0RF0LE_1LA0RG_0RF1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_94 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1LE1LA_1LC0LG_1RA0LE_0LB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RF_1RE1RA_1RC0RG_1LA0RE_0RB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_004_95 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1LE1LA_1LC0LG_1RA0LE_0LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RF_1RE1RA_1RC0RG_1LA0RE_0RB1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_004_96 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LE0LD_1LB0LB_0RG1RD_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RE0RD_1RB0RB_0LG1LD_1LE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_97 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LE1RC_0RA0LD_1RG0LB_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RE1LC_0LA0RD_1LG0RB_1RG0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_98 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LE1RC_0RA0LD_1RG0LG_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RE1LC_0LA0RD_1LG0RG_1RG0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_004_99 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LE1RC_0RA0LD_1RG1LB_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RE1LC_0LA0RD_1LG1RB_1RG0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
