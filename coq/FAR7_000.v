(* FAR7_000.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 0/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 21%uint63); (8%uint63, 51%uint63); (9%uint63, 52%uint63); (10%uint63, 53%uint63); (5%uint63, 2%uint63); (11%uint63, 54%uint63); (5%uint63, 3%uint63); (5%uint63, 4%uint63); (5%uint63, 6%uint63); (5%uint63, 12%uint63); (5%uint63, 13%uint63); (14%uint63, 55%uint63); (15%uint63, 56%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (19%uint63, 57%uint63); (20%uint63, 58%uint63); (20%uint63, 58%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (59%uint63, 22%uint63); (61%uint63, 23%uint63); (63%uint63, 24%uint63); (63%uint63, 25%uint63); (63%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (46%uint63, 54%uint63); (5%uint63, 60%uint63); (47%uint63, 54%uint63); (5%uint63, 60%uint63); (48%uint63, 54%uint63); (49%uint63, 54%uint63); (49%uint63, 54%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (62%uint63, 52%uint63); (31%uint63, 56%uint63); (33%uint63, 56%uint63); (5%uint63, 44%uint63); (5%uint63, 45%uint63); (5%uint63, 50%uint63); (5%uint63, 50%uint63); (33%uint63, 56%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (59%uint63, 22%uint63); (5%uint63, 37%uint63); (20%uint63, 58%uint63); (5%uint63, 38%uint63); (5%uint63, 30%uint63); (5%uint63, 39%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (43%uint63, 24%uint63); (45%uint63, 25%uint63); (48%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 31%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 32%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 53%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (52%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 46%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (16%uint63, 3%uint63); (22%uint63, 4%uint63); (31%uint63, 5%uint63); (41%uint63, 6%uint63); (54%uint63, 7%uint63); (54%uint63, 17%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (16%uint63, 20%uint63); (16%uint63, 21%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (13%uint63, 15%uint63); (16%uint63, 23%uint63); (12%uint63, 14%uint63); (54%uint63, 29%uint63); (13%uint63, 19%uint63); (16%uint63, 25%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (12%uint63, 18%uint63); (63%uint63, 32%uint63); (16%uint63, 30%uint63); (63%uint63, 39%uint63); (13%uint63, 24%uint63); (31%uint63, 33%uint63); (31%uint63, 34%uint63); (54%uint63, 44%uint63); (63%uint63, 49%uint63); (12%uint63, 26%uint63); (31%uint63, 40%uint63); (41%uint63, 36%uint63); (41%uint63, 37%uint63); (16%uint63, 42%uint63); (54%uint63, 45%uint63); (54%uint63, 46%uint63); (13%uint63, 35%uint63); (31%uint63, 48%uint63); (41%uint63, 43%uint63); (12%uint63, 38%uint63); (63%uint63, 60%uint63); (54%uint63, 51%uint63); (54%uint63, 44%uint63); (54%uint63, 56%uint63); (54%uint63, 57%uint63); (16%uint63, 50%uint63); (41%uint63, 53%uint63); (31%uint63, 55%uint63); (63%uint63, 60%uint63); (54%uint63, 57%uint63); (13%uint63, 47%uint63); (54%uint63, 51%uint63); (12%uint63, 52%uint63); (41%uint63, 53%uint63); (54%uint63, 29%uint63); (54%uint63, 29%uint63); (16%uint63, 50%uint63); (13%uint63, 58%uint63); (31%uint63, 55%uint63); (16%uint63, 30%uint63); (16%uint63, 30%uint63); (12%uint63, 18%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (20%uint63, 3%uint63); (21%uint63, 4%uint63); (27%uint63, 5%uint63); (28%uint63, 6%uint63); (39%uint63, 7%uint63); (40%uint63, 8%uint63); (50%uint63, 9%uint63); (51%uint63, 10%uint63); (51%uint63, 10%uint63); (56%uint63, 23%uint63); (12%uint63, 11%uint63); (12%uint63, 14%uint63); (58%uint63, 36%uint63); (21%uint63, 22%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (12%uint63, 29%uint63); (12%uint63, 31%uint63); (27%uint63, 26%uint63); (20%uint63, 15%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (28%uint63, 35%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (60%uint63, 36%uint63); (50%uint63, 42%uint63); (62%uint63, 36%uint63); (40%uint63, 30%uint63); (62%uint63, 36%uint63); (62%uint63, 36%uint63); (39%uint63, 32%uint63); (20%uint63, 46%uint63); (56%uint63, 23%uint63); (56%uint63, 23%uint63); (12%uint63, 49%uint63); (12%uint63, 52%uint63); (58%uint63, 36%uint63); (51%uint63, 10%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (21%uint63, 53%uint63); (58%uint63, 36%uint63); (58%uint63, 36%uint63); (62%uint63, 36%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (62%uint63, 36%uint63); (27%uint63, 26%uint63); (50%uint63, 42%uint63); (21%uint63, 22%uint63); (12%uint63, 41%uint63); (21%uint63, 22%uint63); (12%uint63, 43%uint63); (21%uint63, 22%uint63); (12%uint63, 44%uint63); (21%uint63, 22%uint63); (12%uint63, 45%uint63); (62%uint63, 36%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 39%uint63); (11%uint63, 41%uint63); (11%uint63, 43%uint63); (11%uint63, 45%uint63); (11%uint63, 47%uint63); (11%uint63, 50%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (16%uint63, 42%uint63); (16%uint63, 44%uint63); (16%uint63, 46%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (13%uint63, 59%uint63); (13%uint63, 60%uint63); (13%uint63, 61%uint63); (13%uint63, 62%uint63); (13%uint63, 63%uint63); (13%uint63, 63%uint63); (13%uint63, 63%uint63); (13%uint63, 63%uint63); (20%uint63, 10%uint63); (15%uint63, 21%uint63); (15%uint63, 22%uint63); (15%uint63, 23%uint63); (15%uint63, 24%uint63); (12%uint63, 26%uint63); (15%uint63, 25%uint63); (12%uint63, 27%uint63); (17%uint63, 54%uint63); (12%uint63, 28%uint63); (17%uint63, 55%uint63); (12%uint63, 29%uint63); (17%uint63, 56%uint63); (12%uint63, 30%uint63); (17%uint63, 56%uint63); (15%uint63, 25%uint63); (12%uint63, 31%uint63); (12%uint63, 32%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (18%uint63, 57%uint63); (18%uint63, 58%uint63); (18%uint63, 58%uint63); (19%uint63, 34%uint63); (19%uint63, 34%uint63); (14%uint63, 35%uint63); (14%uint63, 36%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 40%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (17%uint63, 2%uint63); (20%uint63, 3%uint63); (26%uint63, 4%uint63); (27%uint63, 5%uint63); (44%uint63, 6%uint63); (53%uint63, 7%uint63); (53%uint63, 8%uint63); (53%uint63, 9%uint63); (53%uint63, 10%uint63); (53%uint63, 10%uint63); (12%uint63, 13%uint63); (14%uint63, 16%uint63); (36%uint63, 18%uint63); (23%uint63, 35%uint63); (21%uint63, 19%uint63); (41%uint63, 24%uint63); (15%uint63, 13%uint63); (20%uint63, 50%uint63); (41%uint63, 33%uint63); (22%uint63, 13%uint63); (28%uint63, 35%uint63); (37%uint63, 19%uint63); (23%uint63, 47%uint63); (20%uint63, 50%uint63); (21%uint63, 30%uint63); (32%uint63, 13%uint63); (34%uint63, 13%uint63); (23%uint63, 52%uint63); (21%uint63, 31%uint63); (41%uint63, 39%uint63); (41%uint63, 40%uint63); (42%uint63, 19%uint63); (20%uint63, 50%uint63); (43%uint63, 19%uint63); (41%uint63, 24%uint63); (25%uint63, 13%uint63); (38%uint63, 35%uint63); (23%uint63, 52%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (29%uint63, 13%uint63); (45%uint63, 35%uint63); (46%uint63, 35%uint63); (49%uint63, 13%uint63); (23%uint63, 52%uint63); (23%uint63, 52%uint63); (41%uint63, 24%uint63); (21%uint63, 51%uint63); (43%uint63, 19%uint63); (26%uint63, 4%uint63); (41%uint63, 40%uint63); (41%uint63, 24%uint63); (63%uint63, 13%uint63); (41%uint63, 40%uint63); (41%uint63, 40%uint63); (23%uint63, 52%uint63); (21%uint63, 54%uint63); (21%uint63, 55%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (43%uint63, 19%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (26%uint63, 3%uint63); (6%uint63, 17%uint63); (33%uint63, 5%uint63); (8%uint63, 18%uint63); (34%uint63, 7%uint63); (10%uint63, 28%uint63); (39%uint63, 9%uint63); (13%uint63, 35%uint63); (45%uint63, 11%uint63); (16%uint63, 37%uint63); (21%uint63, 38%uint63); (51%uint63, 12%uint63); (19%uint63, 14%uint63); (25%uint63, 44%uint63); (54%uint63, 15%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (33%uint63, 29%uint63); (27%uint63, 52%uint63); (57%uint63, 20%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (27%uint63, 52%uint63); (60%uint63, 24%uint63); (26%uint63, 43%uint63); (60%uint63, 24%uint63); (30%uint63, 14%uint63); (8%uint63, 56%uint63); (33%uint63, 36%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (26%uint63, 49%uint63); (26%uint63, 53%uint63); (40%uint63, 14%uint63); (8%uint63, 59%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (26%uint63, 55%uint63); (33%uint63, 46%uint63); (33%uint63, 47%uint63); (33%uint63, 50%uint63); (61%uint63, 17%uint63); (48%uint63, 14%uint63); (26%uint63, 63%uint63); (8%uint63, 59%uint63); (8%uint63, 59%uint63); (33%uint63, 50%uint63); (61%uint63, 17%uint63); (8%uint63, 59%uint63); (26%uint63, 63%uint63); (48%uint63, 14%uint63); (61%uint63, 17%uint63); (26%uint63, 63%uint63); (61%uint63, 17%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (34%uint63, 62%uint63); (10%uint63, 28%uint63); (61%uint63, 17%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 43%uint63); (19%uint63, 3%uint63); (5%uint63, 44%uint63); (25%uint63, 6%uint63); (28%uint63, 7%uint63); (38%uint63, 45%uint63); (39%uint63, 46%uint63); (32%uint63, 23%uint63); (8%uint63, 44%uint63); (33%uint63, 26%uint63); (34%uint63, 27%uint63); (10%uint63, 44%uint63); (11%uint63, 44%uint63); (35%uint63, 29%uint63); (36%uint63, 30%uint63); (37%uint63, 31%uint63); (37%uint63, 31%uint63); (14%uint63, 44%uint63); (19%uint63, 9%uint63); (15%uint63, 44%uint63); (16%uint63, 44%uint63); (17%uint63, 44%uint63); (39%uint63, 47%uint63); (17%uint63, 44%uint63); (19%uint63, 12%uint63); (39%uint63, 49%uint63); (39%uint63, 50%uint63); (19%uint63, 13%uint63); (39%uint63, 51%uint63); (39%uint63, 52%uint63); (39%uint63, 52%uint63); (19%uint63, 18%uint63); (19%uint63, 20%uint63); (19%uint63, 21%uint63); (19%uint63, 22%uint63); (19%uint63, 24%uint63); (19%uint63, 24%uint63); (59%uint63, 40%uint63); (60%uint63, 41%uint63); (42%uint63, 46%uint63); (48%uint63, 46%uint63); (60%uint63, 53%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (60%uint63, 55%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (54%uint63, 46%uint63); (60%uint63, 57%uint63); (56%uint63, 46%uint63); (60%uint63, 58%uint63); (61%uint63, 46%uint63); (61%uint63, 46%uint63); (19%uint63, 62%uint63); (19%uint63, 63%uint63); (60%uint63, 58%uint63); (11%uint63, 44%uint63); (11%uint63, 44%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (10%uint63, 6%uint63); (24%uint63, 7%uint63); (25%uint63, 11%uint63); (14%uint63, 12%uint63); (36%uint63, 9%uint63); (26%uint63, 16%uint63); (8%uint63, 13%uint63); (27%uint63, 17%uint63); (49%uint63, 15%uint63); (37%uint63, 19%uint63); (10%uint63, 18%uint63); (39%uint63, 22%uint63); (8%uint63, 20%uint63); (61%uint63, 21%uint63); (62%uint63, 23%uint63); (35%uint63, 56%uint63); (37%uint63, 38%uint63); (10%uint63, 45%uint63); (8%uint63, 33%uint63); (62%uint63, 28%uint63); (8%uint63, 34%uint63); (24%uint63, 29%uint63); (24%uint63, 30%uint63); (24%uint63, 31%uint63); (24%uint63, 32%uint63); (8%uint63, 40%uint63); (36%uint63, 41%uint63); (36%uint63, 42%uint63); (36%uint63, 43%uint63); (36%uint63, 44%uint63); (10%uint63, 63%uint63); (10%uint63, 63%uint63); (39%uint63, 48%uint63); (25%uint63, 47%uint63); (39%uint63, 55%uint63); (37%uint63, 38%uint63); (24%uint63, 46%uint63); (10%uint63, 63%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (8%uint63, 60%uint63); (35%uint63, 56%uint63); (36%uint63, 54%uint63); (49%uint63, 15%uint63); (62%uint63, 28%uint63); (25%uint63, 47%uint63); (35%uint63, 56%uint63); (35%uint63, 56%uint63); (35%uint63, 56%uint63); (35%uint63, 56%uint63); (8%uint63, 60%uint63); (62%uint63, 28%uint63); (37%uint63, 19%uint63); (10%uint63, 50%uint63); (10%uint63, 51%uint63); (10%uint63, 52%uint63); (10%uint63, 53%uint63); (25%uint63, 47%uint63); (25%uint63, 47%uint63); (35%uint63, 56%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_000_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RF_1RE0RF_1RF1RA_1RG0LG_1LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LF_1LE0LF_1LF1LA_1LG0RG_1RB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_01 : ~halts (TM_from_str "1RB---_0LC---_0LG0LD_0RE0RG_1LD1RF_1RE0RB_1RD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC---_0RG0RD_0LE0LG_1RD1LF_1LE0LB_1LD1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_02 : ~halts (TM_from_str "1RB---_0LC0LB_1LE0RD_1RC1RF_0RF0LE_0LG1RA_1LB1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RB_1RE0LD_1LC1LF_0LF0RE_0RG1LA_1RB1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_03 : ~halts (TM_from_str "1RB---_0LC0LB_1LF0RD_1RE0RG_1RC0LB_1LE0LF_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RB_1RF0LD_1LE0LG_1LC0RB_1RE0RF_1RB1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_04 : ~halts (TM_from_str "1RB---_0LC0LB_1RF0RD_1RE0RA_0RC1RB_1LG0LD_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RB_1LF0LD_1LE0LA_0LC1LB_1RG0RD_0RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_05 : ~halts (TM_from_str "1RB---_0LC0LD_1RD1LB_0RE0RC_1LD1RF_1RE0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RD_1LD1RB_0LE0LC_1RD1LF_1LE0LG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_06 : ~halts (TM_from_str "1RB---_0LC0LD_1RD1LB_0RE0RC_1RG1RF_1RE0RA_1LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RD_1LD1RB_0LE0LC_1LG1LF_1LE0LA_1RC0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_07 : ~halts (TM_from_str "1RB---_0LC0LE_1RD0LD_1LB0RG_1LF0RC_1RE0LB_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RE_1LD0RD_1RB0LG_1RF0LC_1LE0RB_1RF1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_08 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0LD_1RC0RG_0LG1LF_1RD0LC_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0RD_1LC0LG_0RG1RF_1LD0RC_0LF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_09 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LD_0RE0RD_1RG0LF_0LB0LG_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RF_1LD1RD_0LE0LD_1LG0RF_0RB0RG_1RF1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_10 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LD_0RE0RD_1RG1RF_0LB0LG_1LF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RF_1LD1RD_0LE0LD_1LG1LF_0RB0RG_1RF1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_11 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0RD_1RC1RD_1LF1RG_1LD0LB_1LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RF_1LE0LD_1LC1LD_1RF1LG_1RD0RB_1RC1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RD0RD_1RE0RB_1RF1RC_1LG1RA_1LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RG_1LD0LD_1LE0LB_1LF1LC_1RG1LA_1RB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_13 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_1LB0LB_1RF0RC_1RG0RA_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0RG_1LE0RD_1RB0RB_1LF0LC_1LG0LA_1RC0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_14 : ~halts (TM_from_str "1RB---_0LC0RA_1LF0RD_0RE1RG_1RC0LF_1LE0LB_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LA_1RF0LD_0LE1LG_1LC0RF_1RE0RB_0RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_15 : ~halts (TM_from_str "1RB---_0LC0RA_1LF0RD_0RE1RG_1RC0LF_1LE0LB_0LG1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LA_1RF0LD_0LE1LG_1LC0RF_1RE0RB_0RG1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_16 : ~halts (TM_from_str "1RB---_0LC0RB_1LE1LD_1LB1LE_1RF0LB_1RC1RG_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LB_1RE1RD_1RB1RE_1LF0RB_1LC1LG_0LE0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_17 : ~halts (TM_from_str "1RB---_0LC0RC_0RG0RD_1LE0RA_1LF0LE_1RG0LD_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LC_0LG0LD_1RE0LA_1RF0RE_1LG0RD_1LB0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_000_18 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB0LC_1RF1RC_1RG0LD_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB0RC_1LF1LC_1LG0RD_1RF0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_19 : ~halts (TM_from_str "1RB---_0LC0RE_0LE1LD_1RB0LG_0RF0LD_1RG0RA_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_0RE1RD_1LB0RG_0LF0RD_1LG0LA_1RC1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_20 : ~halts (TM_from_str "1RB---_0LC0RE_0LG1LD_1RB0LF_0RF1RA_1LC0RG_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_0RG1RD_1LB0RF_0LF1LA_1RC0LG_1LB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_21 : ~halts (TM_from_str "1RB---_0LC0RE_1LE0LD_0LE0RB_1RF0LB_0RG1RG_1LD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1RE0RD_0RE0LB_1LF0RB_0LG1LG_1RD1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_22 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1RD_0LB1RA_1RC0LF_1LG0LF_1LB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1RE1LD_0RB1LA_1LC0RF_1RG0RF_1RB0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_23 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1LD_0LE0RF_1LB0RA_1RD0RG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1RF1RD_0RE0LF_1RB0LA_1LD0LG_0RD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_24 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1LD_0LE1LC_1RA0LD_0RG0RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1RF1RD_0RE1RC_1LA0RD_0LG0LG_0LD1LG") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_25 : ~halts (TM_from_str "1RB---_0LC0RE_1RA1LD_1LB0LD_0RF0LE_1RG1RA_0RD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1LA1RD_1RB0RD_0LF0RE_1LG1LA_0LD0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_26 : ~halts (TM_from_str "1RB---_0LC0RE_1RA1LD_1LB0LD_0RF0LE_1RG1RA_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1LA1RD_1RB0RD_0LF0RE_1LG1LA_0LD1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_27 : ~halts (TM_from_str "1RB---_0LC0RE_1RD0LB_1RA1RC_1RF0RC_1LG0RF_1LC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LE_1LD0RB_1LA1LC_1LF0LC_1RG0LF_1RC1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_28 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_1RE0RA_0LF0RC_1LC1LE_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_1LE0LA_0RF0LC_1RC1RE_1LD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_29 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_0LB1LG_1LA1RC_1RG1RE_1LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_0RB1RG_1RA1LC_1LG1LE_1RD1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_30 : ~halts (TM_from_str "1RB---_0LC0RF_0RG0LD_1RE1LE_1LD1LB_1RE1RG_1LA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LF_0LG0RD_1LE1RE_1RD1RB_1LE1LG_1RA1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_31 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_1RC0RA_0LF0LC_0RG0LE_1LD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LF_1RE0LD_1LC0LA_0RF0RC_0LG0RE_1RD1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_32 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0LD_1LE1LB_1RF0LD_1RD0RA_0RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0RD_1RE1RB_1LF0RD_1LD0LA_0LE0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_33 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_1LB0LD_1RF0RA_1LC0RE_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1RD_1RB0RD_1LF0LA_1RC0LE_0RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_34 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0RD_1RE0LB_0LF1RG_1RC0RF_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RC_1RD0LD_1LE0RB_0RF1LG_1LC0LF_1LA0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_35 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0RD_1RE0LB_1LF1RF_1RA0RG_0LD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RC_1RD0LD_1LE0RB_1RF1LF_1LA0LG_0RD1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_36 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0RD_1RE0LB_1LF1RF_1RA0RG_1RC1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RC_1RD0LD_1LE0RB_1RF1LF_1LA0LG_1LC1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_37 : ~halts (TM_from_str "1RB---_0LC1LC_1RD0LB_0RE1RC_0RF0RA_1LF1LG_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RC_1LD0RB_0LE1LC_0LF0LA_1RF1RG_0LD0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_38 : ~halts (TM_from_str "1RB---_0LC1LD_1RA0LB_1LE0RF_0LC0RC_1RG1RF_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RD_1LA0RB_1RE0LF_0RC0LC_1LG1LF_0LD1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_39 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1RD_0RB0RE_1LF0LG_1RC0LE_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1LD_0LB0LE_1RF0RG_1LC0RE_0LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_40 : ~halts (TM_from_str "1RB---_0LC1RA_1LF1RD_1RE0LE_0RC1LG_0LD0RA_0LF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LA_1RF1LD_1LE0RE_0LC1RG_0RD0LA_0RF0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_41 : ~halts (TM_from_str "1RB---_0LC1RB_0LF1LD_1LE0RG_0LB0LE_1RF0RD_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LB_0RF1RD_1RE0LG_0RB0RE_1LF0LD_0LD0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_42 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA0LF_0RF1RD_1RB1RG_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_1LA0RF_0LF1LD_1LB1LG_1RG0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_43 : ~halts (TM_from_str "1RB---_0LC1RE_0RF1LD_1LE0LB_1LC0RF_1RA1RG_0RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LE_0LF1RD_1RE0RB_1RC0LF_1LA1LG_0LD1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_44 : ~halts (TM_from_str "1RB---_0LC1RF_1RC0RD_1LE0RA_1LF1RF_0LG0RE_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LF_1LC0LD_1RE0LA_1RF1LF_0RG0LE_0LA0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_45 : ~halts (TM_from_str "1RB---_0LC1RF_1RG0LD_1LE1LD_1LF0LB_1LC0RF_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0RC1LF_1LG0RD_1RE1RD_1RF0RB_1RC0LF_1LA0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_46 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RA_1RE0RG_1LF1RD_1RC0LF_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LA_1LE0LG_1RF1LD_1LC0RF_0RC0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_47 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1LB0RF_1LC0LD_0RG0LB_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RE_1RB0LF_1RC0RD_0LG0RB_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_48 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1LB0RF_1LC0LD_0RG1LG_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RE_1RB0LF_1RC0RD_0LG1RG_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_49 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1LB0RF_1LC0LD_0RG1RD_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RE_1RB0LF_1RC0RD_0LG1LD_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_50 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RF_0LA1LE_1RB0LE_0RG0RB_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LF_0RA1RE_1LB0RE_0LG0LB_1RG0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_51 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB1LF_1RB0RA_0LG0LF_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LE_1RB1RF_1LB0LA_0RG0RF_0RD0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_52 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB1LF_1RB0RA_0LG0LF_0LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LE_1RB1RF_1LB0LA_0RG0RF_0RD0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_53 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RG_1LE0RA_0LB0LF_1LC0LE_1RE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LG_1RE0LA_0RB0RF_1RC0RE_1LE1RF") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_54 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RF_1LE0LG_1RF0RB_0RG1RA_1LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LF_1RE0RG_1LF0LB_0LG1LA_1RC0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_55 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RA_1LE1LB_0LF0LG_1RG1RF_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LA_1RE1RB_0RF0RG_1LG1LF_0RD0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_56 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_0RE0LD_0LA0LC_0RG0RB_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_0LE0RD_0RA0RC_0LG0LB_1RG0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_57 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1RB0LD_0LA1LD_0RG0RB_1LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1LB0RD_0RA1RD_0LG0LB_1RG0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_58 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LE0RB_1RF0LD_0RG1LB_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RE0LB_1LF0RD_0LG1RB_0LC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_59 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LE0RB_1RF0LD_0RG1LB_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RE0LB_1LF0RD_0LG1RB_0LF0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_60 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RF_1LB1RA_1LF1LC_1RC0LG_1LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LF_1RB1LA_1RF1RC_1LC0RG_1RF0RE") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_61 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0RG_0LF0LD_0RD0LD_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RB0LG_0RF0RD_0LD0RD_0RA0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_62 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0RG_1LF0LD_0RC1RB_0LA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RB0LG_1RF0RD_0LC1LB_0RA0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_63 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1RE0RG_1LB1LF_1RG0LF_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LC_1LE0LG_1RB1RF_1LG0RF_0RG1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_64 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LB0LC_1RC0LB_0RG1RA_1RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LF_1RB0RC_1LC0RB_0LG1LA_1LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_65 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LB0RF_1RC0LB_1RC1RF_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RB0LF_1LC0RB_1LC1LF_0LC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_66 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LB0RF_1RC0LB_1RC1RF_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RB0LF_1LC0RB_1LC1LF_0LE1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_67 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_1LE0LD_0RB0LC_1RG1RA_0RE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_1RE0RD_0LB0RC_1LG1LA_0LE0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_000_68 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1LE1RA_1LG0LF_1LG1LC_1RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1RE1LA_1RG0RF_1RG1RC_1LC0RE") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_69 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RF_1LF0LE_1RG0LC_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LF_1RF0RE_1LG0RC_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_70 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_0RE0RB_1LF0RA_1LB0LF_1LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_0LE0LB_1RF0LA_1RB0RF_1RF0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_71 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LF_1RE0LE_1LD1LC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RF_1LE0RE_1RD1RC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_72 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LF_1RE0LE_1LD1LC_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RF_1LE0RE_1RD1RC_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_000_73 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_1LC1RC_0LG0RF_0LE1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_1RC1LC_0RG0LF_0RE1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_74 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RD_0LE0LC_0LF0LC_1RG0LF_1RG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LD_0RE0RC_0RF0RC_1LG0RF_1LG0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_000_75 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RD_0LE0LC_0LF0LC_1RG0RD_1RG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LD_0RE0RC_0RF0RC_1LG0LD_1LG0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_76 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_0RE1LD_1LC1RC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_0LE1RD_1RC1LC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_77 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_0RE1LD_1LE1RC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_0LE1RD_1RE1LC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_78 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LD_1LC1LC_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RD_1RC1RC_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_79 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LD_1LC1LD_1RA1LG_0RG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RD_1RC1RD_1LA1RG_0LG0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_80 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LD_1LC1LF_1RA1LG_0RG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RD_1RC1RF_1LA1RG_0LG0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_81 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LE_1LC1LG_1RA0RE_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RE_1RC1RG_1LA0LE_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_82 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LE_1LC1LG_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RE_1RC1RG_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_83 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LE_1LC1RG_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RE_1RC1LG_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_84 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LE_1LF1LG_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RE_1RF1RG_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_85 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LE_1LF1RG_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RE_1RF1LG_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_86 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LC1LC_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RC1RC_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_87 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LC1LD_1RA1LG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RC1RD_1LA1RG_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_88 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LC1LD_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RC1RD_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_89 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LD1LC_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RD1RC_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_90 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LD1LD_1RA1LG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RD1RD_1LA1RG_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_91 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LD1LD_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RD1RD_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_92 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LD1RB_0RE1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RD1LB_0LE1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_93 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LF1LC_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RF1RC_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_94 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LF1LD_1RA1LG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RF1RD_1LA1RG_0LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_95 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LF_1LF1LD_1RA1LG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RF_1RF1RD_1LA1RG_1LE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_96 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE1LE_1LC1RC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE1RE_1RC1LC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_97 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE1LE_1LD1RC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE1RE_1RD1LC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_98 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE1LE_1LF1RC_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1LE1RE_1RF1LC_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_000_99 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LD_1LD1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RD_1RD1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
