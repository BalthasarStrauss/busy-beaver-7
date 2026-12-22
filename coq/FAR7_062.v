(* FAR7_062.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 62/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 4%uint63); (3%uint63, 24%uint63); (22%uint63, 6%uint63); (5%uint63, 27%uint63); (36%uint63, 7%uint63); (8%uint63, 48%uint63); (9%uint63, 49%uint63); (36%uint63, 10%uint63); (36%uint63, 11%uint63); (12%uint63, 51%uint63); (13%uint63, 53%uint63); (36%uint63, 14%uint63); (36%uint63, 15%uint63); (16%uint63, 53%uint63); (17%uint63, 53%uint63); (36%uint63, 18%uint63); (36%uint63, 19%uint63); (20%uint63, 53%uint63); (20%uint63, 53%uint63); (36%uint63, 19%uint63); (43%uint63, 23%uint63); (45%uint63, 29%uint63); (26%uint63, 52%uint63); (25%uint63, 24%uint63); (28%uint63, 6%uint63); (36%uint63, 34%uint63); (30%uint63, 24%uint63); (45%uint63, 31%uint63); (40%uint63, 52%uint63); (32%uint63, 6%uint63); (41%uint63, 52%uint63); (45%uint63, 33%uint63); (42%uint63, 52%uint63); (39%uint63, 49%uint63); (47%uint63, 53%uint63); (46%uint63, 29%uint63); (26%uint63, 52%uint63); (26%uint63, 52%uint63); (36%uint63, 35%uint63); (36%uint63, 62%uint63); (36%uint63, 62%uint63); (36%uint63, 62%uint63); (43%uint63, 37%uint63); (26%uint63, 52%uint63); (43%uint63, 38%uint63); (43%uint63, 44%uint63); (36%uint63, 15%uint63); (55%uint63, 24%uint63); (56%uint63, 24%uint63); (36%uint63, 19%uint63); (58%uint63, 24%uint63); (30%uint63, 24%uint63); (60%uint63, 24%uint63); (42%uint63, 52%uint63); (63%uint63, 6%uint63); (63%uint63, 6%uint63); (42%uint63, 52%uint63); (63%uint63, 6%uint63); (42%uint63, 52%uint63); (63%uint63, 6%uint63); (42%uint63, 52%uint63); (39%uint63, 49%uint63); (45%uint63, 54%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (13%uint63, 3%uint63); (16%uint63, 4%uint63); (22%uint63, 5%uint63); (30%uint63, 7%uint63); (24%uint63, 8%uint63); (35%uint63, 10%uint63); (33%uint63, 14%uint63); (24%uint63, 12%uint63); (43%uint63, 11%uint63); (63%uint63, 15%uint63); (33%uint63, 23%uint63); (24%uint63, 18%uint63); (13%uint63, 17%uint63); (63%uint63, 20%uint63); (24%uint63, 21%uint63); (16%uint63, 19%uint63); (33%uint63, 26%uint63); (22%uint63, 29%uint63); (63%uint63, 20%uint63); (33%uint63, 27%uint63); (24%uint63, 25%uint63); (13%uint63, 32%uint63); (34%uint63, 28%uint63); (33%uint63, 38%uint63); (13%uint63, 40%uint63); (13%uint63, 41%uint63); (48%uint63, 39%uint63); (30%uint63, 37%uint63); (24%uint63, 45%uint63); (22%uint63, 49%uint63); (16%uint63, 31%uint63); (24%uint63, 53%uint63); (50%uint63, 42%uint63); (24%uint63, 51%uint63); (16%uint63, 52%uint63); (35%uint63, 44%uint63); (13%uint63, 58%uint63); (13%uint63, 36%uint63); (16%uint63, 46%uint63); (16%uint63, 47%uint63); (48%uint63, 57%uint63); (24%uint63, 54%uint63); (43%uint63, 55%uint63); (33%uint63, 38%uint63); (22%uint63, 59%uint63); (22%uint63, 60%uint63); (24%uint63, 53%uint63); (30%uint63, 62%uint63); (50%uint63, 56%uint63); (33%uint63, 38%uint63); (22%uint63, 29%uint63); (33%uint63, 23%uint63); (33%uint63, 38%uint63); (63%uint63, 15%uint63); (48%uint63, 57%uint63); (13%uint63, 61%uint63); (16%uint63, 47%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (16%uint63, 52%uint63); (35%uint63, 44%uint63); (24%uint63, 54%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 39%uint63); (19%uint63, 3%uint63); (5%uint63, 40%uint63); (27%uint63, 7%uint63); (31%uint63, 10%uint63); (32%uint63, 18%uint63); (38%uint63, 41%uint63); (33%uint63, 20%uint63); (34%uint63, 21%uint63); (43%uint63, 42%uint63); (35%uint63, 25%uint63); (36%uint63, 29%uint63); (37%uint63, 30%uint63); (37%uint63, 30%uint63); (6%uint63, 40%uint63); (8%uint63, 40%uint63); (9%uint63, 40%uint63); (43%uint63, 44%uint63); (19%uint63, 15%uint63); (43%uint63, 45%uint63); (43%uint63, 46%uint63); (11%uint63, 40%uint63); (12%uint63, 40%uint63); (13%uint63, 40%uint63); (43%uint63, 47%uint63); (14%uint63, 40%uint63); (19%uint63, 16%uint63); (14%uint63, 40%uint63); (43%uint63, 48%uint63); (43%uint63, 48%uint63); (19%uint63, 17%uint63); (19%uint63, 22%uint63); (19%uint63, 23%uint63); (19%uint63, 24%uint63); (19%uint63, 26%uint63); (19%uint63, 28%uint63); (19%uint63, 28%uint63); (60%uint63, 49%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (61%uint63, 50%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (51%uint63, 42%uint63); (52%uint63, 42%uint63); (61%uint63, 53%uint63); (61%uint63, 56%uint63); (54%uint63, 42%uint63); (61%uint63, 58%uint63); (61%uint63, 59%uint63); (55%uint63, 42%uint63); (61%uint63, 59%uint63); (57%uint63, 42%uint63); (57%uint63, 42%uint63); (19%uint63, 62%uint63); (19%uint63, 63%uint63); (9%uint63, 40%uint63); (9%uint63, 40%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (8%uint63, 45%uint63); (9%uint63, 47%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (10%uint63, 49%uint63); (11%uint63, 51%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 53%uint63); (13%uint63, 55%uint63); (19%uint63, 57%uint63); (20%uint63, 59%uint63); (20%uint63, 59%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (48%uint63, 22%uint63); (50%uint63, 23%uint63); (52%uint63, 24%uint63); (54%uint63, 25%uint63); (56%uint63, 26%uint63); (58%uint63, 27%uint63); (58%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (39%uint63, 51%uint63); (4%uint63, 17%uint63); (41%uint63, 51%uint63); (4%uint63, 17%uint63); (42%uint63, 51%uint63); (43%uint63, 51%uint63); (43%uint63, 51%uint63); (31%uint63, 55%uint63); (33%uint63, 55%uint63); (4%uint63, 37%uint63); (33%uint63, 55%uint63); (4%uint63, 38%uint63); (4%uint63, 40%uint63); (4%uint63, 40%uint63); (60%uint63, 47%uint63); (48%uint63, 22%uint63); (61%uint63, 47%uint63); (48%uint63, 22%uint63); (4%uint63, 44%uint63); (48%uint63, 22%uint63); (4%uint63, 46%uint63); (48%uint63, 22%uint63); (4%uint63, 62%uint63); (48%uint63, 22%uint63); (4%uint63, 62%uint63); (48%uint63, 22%uint63); (4%uint63, 62%uint63); (48%uint63, 22%uint63); (4%uint63, 62%uint63); (48%uint63, 22%uint63); (4%uint63, 30%uint63); (4%uint63, 32%uint63); (63%uint63, 47%uint63); (4%uint63, 34%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (27%uint63, 3%uint63); (6%uint63, 16%uint63); (33%uint63, 5%uint63); (8%uint63, 17%uint63); (34%uint63, 7%uint63); (10%uint63, 29%uint63); (37%uint63, 9%uint63); (13%uint63, 36%uint63); (45%uint63, 11%uint63); (18%uint63, 38%uint63); (19%uint63, 39%uint63); (47%uint63, 12%uint63); (21%uint63, 14%uint63); (23%uint63, 44%uint63); (24%uint63, 14%uint63); (25%uint63, 14%uint63); (51%uint63, 15%uint63); (55%uint63, 20%uint63); (26%uint63, 53%uint63); (33%uint63, 28%uint63); (26%uint63, 53%uint63); (60%uint63, 22%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (60%uint63, 22%uint63); (27%uint63, 43%uint63); (8%uint63, 54%uint63); (32%uint63, 14%uint63); (8%uint63, 57%uint63); (8%uint63, 58%uint63); (33%uint63, 35%uint63); (27%uint63, 52%uint63); (27%uint63, 56%uint63); (8%uint63, 58%uint63); (40%uint63, 14%uint63); (27%uint63, 59%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (33%uint63, 46%uint63); (33%uint63, 48%uint63); (33%uint63, 50%uint63); (63%uint63, 16%uint63); (49%uint63, 14%uint63); (27%uint63, 62%uint63); (8%uint63, 58%uint63); (27%uint63, 62%uint63); (8%uint63, 58%uint63); (33%uint63, 50%uint63); (8%uint63, 58%uint63); (27%uint63, 62%uint63); (63%uint63, 16%uint63); (49%uint63, 14%uint63); (25%uint63, 14%uint63); (27%uint63, 62%uint63); (63%uint63, 16%uint63); (25%uint63, 14%uint63); (25%uint63, 14%uint63); (63%uint63, 16%uint63); (27%uint63, 62%uint63); (10%uint63, 29%uint63); (63%uint63, 16%uint63); (34%uint63, 61%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (28%uint63, 3%uint63); (6%uint63, 15%uint63); (33%uint63, 5%uint63); (8%uint63, 16%uint63); (35%uint63, 7%uint63); (10%uint63, 26%uint63); (39%uint63, 9%uint63); (12%uint63, 34%uint63); (45%uint63, 11%uint63); (17%uint63, 36%uint63); (50%uint63, 13%uint63); (19%uint63, 37%uint63); (21%uint63, 14%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (54%uint63, 18%uint63); (24%uint63, 44%uint63); (57%uint63, 20%uint63); (27%uint63, 52%uint63); (33%uint63, 29%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (61%uint63, 25%uint63); (27%uint63, 52%uint63); (32%uint63, 14%uint63); (61%uint63, 25%uint63); (28%uint63, 43%uint63); (8%uint63, 56%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (33%uint63, 38%uint63); (28%uint63, 48%uint63); (40%uint63, 14%uint63); (28%uint63, 53%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (8%uint63, 59%uint63); (28%uint63, 55%uint63); (33%uint63, 46%uint63); (33%uint63, 49%uint63); (33%uint63, 51%uint63); (63%uint63, 15%uint63); (47%uint63, 14%uint63); (28%uint63, 62%uint63); (8%uint63, 59%uint63); (33%uint63, 51%uint63); (63%uint63, 15%uint63); (8%uint63, 59%uint63); (28%uint63, 62%uint63); (8%uint63, 59%uint63); (47%uint63, 14%uint63); (63%uint63, 15%uint63); (28%uint63, 62%uint63); (63%uint63, 15%uint63); (23%uint63, 14%uint63); (28%uint63, 62%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (10%uint63, 26%uint63); (28%uint63, 62%uint63); (63%uint63, 15%uint63); (35%uint63, 60%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (40%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (47%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 34%uint63); (19%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (17%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (53%uint63, 21%uint63); (40%uint63, 61%uint63); (41%uint63, 24%uint63); (40%uint63, 63%uint63); (41%uint63, 24%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 58%uint63); (7%uint63, 60%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 60%uint63); (9%uint63, 60%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 60%uint63); (13%uint63, 60%uint63); (19%uint63, 60%uint63); (20%uint63, 60%uint63); (20%uint63, 60%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (57%uint63, 22%uint63); (59%uint63, 23%uint63); (61%uint63, 24%uint63); (62%uint63, 25%uint63); (63%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (49%uint63, 60%uint63); (4%uint63, 17%uint63); (50%uint63, 60%uint63); (4%uint63, 17%uint63); (51%uint63, 60%uint63); (52%uint63, 60%uint63); (54%uint63, 60%uint63); (56%uint63, 60%uint63); (56%uint63, 60%uint63); (40%uint63, 60%uint63); (4%uint63, 48%uint63); (42%uint63, 60%uint63); (4%uint63, 53%uint63); (44%uint63, 60%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (45%uint63, 60%uint63); (45%uint63, 60%uint63); (31%uint63, 60%uint63); (4%uint63, 39%uint63); (4%uint63, 41%uint63); (4%uint63, 43%uint63); (4%uint63, 46%uint63); (33%uint63, 60%uint63); (4%uint63, 47%uint63); (33%uint63, 60%uint63); (4%uint63, 47%uint63); (4%uint63, 30%uint63); (57%uint63, 22%uint63); (4%uint63, 32%uint63); (57%uint63, 22%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 22%uint63); (3%uint63, 21%uint63); (6%uint63, 43%uint63); (7%uint63, 43%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (9%uint63, 43%uint63); (5%uint63, 30%uint63); (14%uint63, 43%uint63); (15%uint63, 43%uint63); (16%uint63, 43%uint63); (17%uint63, 43%uint63); (5%uint63, 35%uint63); (5%uint63, 36%uint63); (5%uint63, 37%uint63); (5%uint63, 38%uint63); (20%uint63, 43%uint63); (20%uint63, 43%uint63); (5%uint63, 38%uint63); (4%uint63, 39%uint63); (44%uint63, 23%uint63); (8%uint63, 47%uint63); (44%uint63, 27%uint63); (44%uint63, 28%uint63); (44%uint63, 29%uint63); (10%uint63, 47%uint63); (11%uint63, 47%uint63); (12%uint63, 47%uint63); (44%uint63, 31%uint63); (13%uint63, 47%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (19%uint63, 47%uint63); (44%uint63, 32%uint63); (44%uint63, 33%uint63); (44%uint63, 34%uint63); (44%uint63, 34%uint63); (40%uint63, 41%uint63); (45%uint63, 43%uint63); (42%uint63, 41%uint63); (46%uint63, 43%uint63); (44%uint63, 57%uint63); (6%uint63, 53%uint63); (5%uint63, 54%uint63); (5%uint63, 55%uint63); (40%uint63, 49%uint63); (50%uint63, 43%uint63); (51%uint63, 41%uint63); (5%uint63, 56%uint63); (52%uint63, 43%uint63); (5%uint63, 55%uint63); (44%uint63, 57%uint63); (44%uint63, 58%uint63); (44%uint63, 59%uint63); (44%uint63, 31%uint63); (48%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (62%uint63, 43%uint63); (51%uint63, 41%uint63); (5%uint63, 56%uint63); (51%uint63, 41%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 8%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (21%uint63, 7%uint63); (23%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 14%uint63); (4%uint63, 16%uint63); (26%uint63, 18%uint63); (13%uint63, 61%uint63); (3%uint63, 19%uint63); (15%uint63, 62%uint63); (3%uint63, 20%uint63); (17%uint63, 63%uint63); (3%uint63, 22%uint63); (26%uint63, 27%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (3%uint63, 35%uint63); (4%uint63, 28%uint63); (3%uint63, 37%uint63); (29%uint63, 63%uint63); (31%uint63, 63%uint63); (3%uint63, 48%uint63); (26%uint63, 36%uint63); (33%uint63, 63%uint63); (3%uint63, 53%uint63); (3%uint63, 38%uint63); (3%uint63, 54%uint63); (3%uint63, 40%uint63); (3%uint63, 56%uint63); (3%uint63, 44%uint63); (4%uint63, 39%uint63); (26%uint63, 36%uint63); (4%uint63, 41%uint63); (4%uint63, 42%uint63); (30%uint63, 63%uint63); (4%uint63, 43%uint63); (32%uint63, 63%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (4%uint63, 43%uint63); (57%uint63, 18%uint63); (58%uint63, 18%uint63); (59%uint63, 18%uint63); (4%uint63, 51%uint63); (3%uint63, 44%uint63); (60%uint63, 18%uint63); (34%uint63, 63%uint63); (60%uint63, 18%uint63); (4%uint63, 28%uint63); (4%uint63, 28%uint63); (3%uint63, 56%uint63); (4%uint63, 28%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (3%uint63, 48%uint63); (21%uint63, 7%uint63); (21%uint63, 7%uint63); (21%uint63, 7%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (33%uint63, 22%uint63); (35%uint63, 23%uint63); (37%uint63, 24%uint63); (53%uint63, 25%uint63); (55%uint63, 26%uint63); (57%uint63, 27%uint63); (59%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 29%uint63); (34%uint63, 21%uint63); (41%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 36%uint63); (46%uint63, 21%uint63); (2%uint63, 38%uint63); (48%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 32%uint63); (2%uint63, 42%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (40%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 45%uint63); (58%uint63, 21%uint63); (2%uint63, 47%uint63); (60%uint63, 21%uint63); (2%uint63, 49%uint63); (60%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 62%uint63); (2%uint63, 51%uint63); (2%uint63, 63%uint63); (2%uint63, 43%uint63); (2%uint63, 63%uint63); (2%uint63, 44%uint63); (2%uint63, 63%uint63); (2%uint63, 44%uint63); (2%uint63, 63%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_062_00 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RE_1LA1LC_0RG0LF_1RB0LB_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LE_1RA1RC_0LG0RF_1LB0RB_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_01 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RE_1RG1LC_0RD0LF_1RB0LB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LE_1LG1RC_0LD0RF_1LB0RB_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_02 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RG_1LB0LE_0RE0RF_0LD1RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LG_1RB0RE_0LE0LF_0RD1LD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RD_1LE0LG_0RE0LA_0LA0LB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LD_1RE0RG_0LE0RA_0RA0RB_---1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RD_1LE0LG_0RE0LA_0LA0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LD_1RE0RG_0LE0RA_0RA0RB_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RD_1LE0LG_0RE0LA_1RG0LB_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LD_1RE0RG_0LE0RA_1LG0RB_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0LG_0LB0LA_0LA0RG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LF_1RE0RG_0RB0RA_0RA0LG_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1LE0LG_0LB0RA_0LA0RG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LF_1RE0RG_0RB0LA_0RA0LG_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1LE0LG_---0LA_0LA0LB_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1RE0RG_---0RA_0RA0RB_0RA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1LE0LG_---0LA_1RG0LB_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1RE0RG_---0RA_1LG0RB_0RA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1LE0LG_---0RA_0LA0LB_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1RE0RG_---0LA_0RA0RB_0RA1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_11 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1RE0LE_1LA1LB_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1LE0RE_1RA1RB_0RA0RB_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_12 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_1RE0LE_1LD1LB_0LA0LB_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_1LE0RE_1RD1RB_0RA0RB_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_13 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RB_1LE0LG_---0LA_1RG0LB_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1LB_1RE0RG_---0RA_1LG0RB_0RD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_14 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE0LE_1LA1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1LG_1LE0RE_1RA1RB_0RA0RB_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_15 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE0LE_1LD1LB_0LA0LB_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1LG_1LE0RE_1RD1RB_0RA0RB_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RF_---0LE_1LC1LF_1LA1LG_1RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LF_---0RE_1RC1RF_1RA1RG_1LD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE0LA_1LB1LA_1LD1RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0LG_1RE0RA_1RB1RA_1RD1LD_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1LD_1LE1RF_---1LC_1LA0LG_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD1RD_1RE1LF_---1RC_1RA0RG_1LB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_19 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RE_1RG1LE_0LF1RB_1LA1LC_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LE_1LG1RE_0RF1LB_1RA1RC_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_20 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD0LA_1LA1LD_1RG0RF_0LC0RF_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD0RA_1RA1RD_1LG0LF_0RC0LF_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_062_21 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RB_1LA0LC_1RF0RB_1RG0LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LB_1RA0RC_1LF0LB_1LG0RD_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_22 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RB_0RE0RG_1LF0LG_0LA0LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0LB_0LE0LG_1RF0RG_0RA0RC_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_23 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1LE0LA_1LF1LC_1RG1LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RA_1RE0RA_1RF1RC_1LG1RE_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_24 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE0LA_1LF1LC_1RG1LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RA_1LE0RA_1RF1RC_1LG1RE_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_25 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE1RD_1RF0LC_1LA0LE_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RA_1LE1LD_1LF0RC_1RA0RE_---0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_26 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_1RE0RA_0LA0LB_0LE1LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RA_1LE0LA_0RA0RB_0RE1RD_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_27 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RB_0RE0LA_1LF0LG_0LA0LC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LB_0LE0RA_1RF0RG_0RA0RC_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_28 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RE_0LC0LB_1RF---_1LA1RG_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LE_0RC0RB_1LF---_1RA1LG_1LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_29 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_0RE1RE_0RF0LF_1LA0RG_0RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_0LE1LE_0LF0RF_1RA0LG_0LA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_30 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RD_1RG0LE_1LC1LA_1LC0RF_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LD_1LG0RE_1RC1RA_1RC0LF_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_31 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RA_1LE0LG_0RC0RA_0LD---_0RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0LA_1RE0RG_0LC0LA_0RD---_0LE0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_32 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD1LE_1RE0RB_1LA0RG_1LC0LF_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD1RE_1LE0LB_1RA0LG_1RC0RF_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_33 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB0RG_---0RE_1RF0LB_1LA0LA_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RB0LG_---0LE_1LF0RB_1RA0RA_0RG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_34 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RA_1LB0RE_0RG1LD_0LA0LC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LA_1RB0LE_0LG1RD_0RA0RC_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_35 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RA_1LB0RE_1RG1LD_0LA0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LA_1RB0LE_1LG1RD_0RA0RC_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_36 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LC1LD_---0RE_1LA0LF_1LE0RB_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_0RC1RD_---0LE_1RA0RF_1RE0LB_0LF1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_37 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LA_1LE---_1LA0RG_1LE0LG_1RE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0RA_1RE---_1RA0LG_1RE0RG_1LE0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_38 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0RB_1LE0LA_0LA0LC_0LB0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0LB_1RE0RA_0RA0RC_0RB0RD_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_39 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RC_1LE0LC_1RF0RD_---0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LC_1RE0RC_1LF0LD_---0LG_1LE1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_40 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RE_0LF1LC_0RA1RF_1RE0LD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LE_0RF1RC_0LA1LF_1LE0RD_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_41 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1LF_1RA0RE_---1LC_1RD0LF_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1RF_1LA0LE_---1RC_1LD0RF_1LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_42 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_1RE1RF_0LA---_1LG0LA_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_1LE1LF_0RA---_1RG0RA_1RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_43 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_1RE1RF_1LA---_1LG0LA_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_1LE1LF_1RA---_1RG0RA_1RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_44 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_1RE1RF_1LD---_1LG0LA_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_1LE1LF_1RD---_1RG0RA_1RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_45 : ~halts (TM_from_str "1RB1LG_0LC---_0RA1RD_0RE0LG_1LF0RC_1LG0RF_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC---_0LA1LD_0LE0RG_1RF0LC_1RG0LF_0RA1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_46 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1LD_1LC0RF_1RD0LC_0RA0RG_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1RD_1RC0LF_1LD0RC_0LA0LG_1LD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_47 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LD1LC_1RD0RE_1RF1LE_1RA0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RD1RC_1LD0LE_1LF1RE_1LA0LA_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_48 : ~halts (TM_from_str "1RB1LG_0LC0LG_0RE0LD_1LB0RF_1RD1RA_1RC---_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC0RG_0LE0RD_1RB0LF_1LD1LA_1LC---_1RE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_49 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LG1RD_0RE---_1LB1RF_1RE0RC_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RG1LD_0LE---_1RB1LF_1LE0LC_0RA0RB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_50 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1RD_0RE1RA_1LA0RC_1LE1RG_1LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC0LF_---1LD_0LE1LA_1RA0LC_1RE1LG_1RE0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_51 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_1RE0LA_1LB0RD_---1RC_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA1RD_1LE0RA_1RB0LD_---1LC_1RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_52 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LA0RD_1RE0LB_0RF---_1RC0LG_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC1RF_1RA0LD_1LE0RB_0LF---_1LC0RG_0RD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_53 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1LC_0LE0RD_0RA0LA_---1RG_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD1RC_0RE0LD_0LA0RA_---1LG_1RC1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_54 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1RE1RB_1RF0RE_1LC0LA_0LF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1LE1LB_1LF0LE_1RC0RA_0RF1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_55 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RD_0RE0LE_1LF0RG_1RA1LE_0RF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LD_0LE0RE_1RF0LG_1LA1RE_0LF0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_56 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_57 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_1LE0RB_0LA0LD_0RE0LE_1RF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_1RE0LB_0RA0RD_0LE0RE_1LF0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_58 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RF_1LE0LG_1RC0LD_0RA0RD_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LF_1RE0RG_1LC0RD_0LA0LD_0LC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_59 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RE_0RE1RE_1LF0RG_1LA---_0LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0LE_0LE1LE_1RF0LG_1RA---_0RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_60 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RB_1RD0RE_1RF---_1LA1RA_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LB_1LD0LE_1LF---_1RA1LA_0RA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_61 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RA_1LB1LE_0LF0LE_0LD0RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LA_1RB1RE_0RF0RE_0RD0LA_---0LF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_62 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RA_1LB1LE_0LF0LE_0LD0RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LA_1RB1RE_0RF0RE_0RD0LA_---1LF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_63 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD0RA_1LE0RF_0LF1LD_1RA0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD0LA_1RE0LF_0RF1RD_1LA0RC_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_062_64 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LB1RD_0LE0RE_0LG1RF_1RC---_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RB1LD_0RE0LE_0RG1LF_1LC---_0RA0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_062_65 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LB1RD_1LE0RE_0LG1RF_---1RC_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RB1LD_1RE0LE_0RG1LF_---1LC_0RA0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_66 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1LD_1RE0LA_1RF0RG_0LC---_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1RD_1LE0RA_1LF0LG_0RC---_0RA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_67 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1LD_1RE0LA_1RF1RB_0LC---_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1RD_1LE0RA_1LF1LB_0RC---_0RA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_68 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1LD_1RE0LA_1RF1RB_0LC---_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1RD_1LE0RA_1LF1LB_0RC---_1LC0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_69 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB1RD_1RC0RG_1RB1LF_0LE0RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LE_1RB1LD_1LC0LG_1LB1RF_0RE0LA_0RF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_70 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0RG_0LE1RE_1LF---_0LG0LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0LG_0RE1LE_1RF---_0RG0RC_1LA0RF") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_71 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_0LE0LB_1RA0LD_0RD1RE_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LA_0RE0RB_1LA0RD_0LD1LE_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_72 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD---_1LE0RA_1RD0LF_0LG1LE_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD---_1RE0LA_1LD0RF_0RG1RE_1LE0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_73 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RE_0LC---_1LA1RC_1RG0LC_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LE_0RC---_1RA1LC_1LG0RC_1RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_74 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1LE_1LC---_1LF0LB_1RA0LE_0RF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1RE_1RC---_1RF0RB_1LA0RE_0LF1LG") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_75 : ~halts (TM_from_str "1RB1LG_0RC1RA_0RD0RG_0LE1RE_1LF---_0LG0LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_0LD0LG_0RE1LE_1RF---_0RG0RC_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_76 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0LC_0RE0RB_---1RF_0LA1RD_1LC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0RC_0LE0LB_---1LF_0RA1LD_1RC1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_77 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LC1RF_1LC1LB_0RA---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RC1LF_1RC1RB_0LA---_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_78 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LC1RF_1LC1LB_0RA---_0RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RC1LF_1RC1RB_0LA---_0LD0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_79 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LC1RF_1LC1LB_0RA---_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RC1LF_1RC1RB_0LA---_1LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_80 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LC1RF_1LC1LB_0RA---_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RC1LF_1RC1RB_0LA---_1LE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_81 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LE1RF_1LC1LB_0RA---_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RE1LF_1RC1RB_0LA---_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_82 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LE1RF_1LC1LB_0RA---_0RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RE1LF_1RC1RB_0LA---_0LD0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_83 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LE1RF_1LC1LB_0RA---_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RE1LF_1RC1RB_0LA---_1LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_84 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LE_1LE1RF_1LC1LB_0RA---_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RE_1RE1LF_1RC1RB_0LA---_1LE0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_85 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_0LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_86 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_0LE0LG_1RF0LD_1LA0RB_0RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_0RE0RG_1LF0RD_1RA0LB_0LF1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_87 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RG_1LE1LF_1RC0LF_0LD0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD0LG_1RE1RF_1LC0RF_0RD0LA_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_88 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LA1LD_1RE1LC_---0RF_0RG0RA_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RB0RC_1RA1RD_1LE1RC_---0LF_0LG0LA_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_89 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE0LA_1RF0RE_0RC1RA_1LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RA_---0RD_1LE0RA_1LF0LE_0LC1LA_1RD0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_90 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD1LC_1RE0RD_1LA1RF_1RG0RA_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD1RC_1LE0LD_1RA1LF_1LG0LA_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_062_91 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LD1LB_1RE0RA_---0RF_0LF0RG_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RC_1RD1RB_1LE0LA_---0LF_0RF0LG_1LD0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_92 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RA0RC_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LA0LC_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_93 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RA0RC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LA0LC_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_94 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RD0LB_---1RE_1LF0RA_1RC1LB_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0RG_1LD0RB_---1LE_1RF0LA_1LC1RB_1LE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_062_95 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LG1RD_---0RE_1LB1RF_1RE0RC_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RG1LD_---0LE_1RB1LF_1LE0LC_0RA0RB") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_96 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RC_1RE0LD_1RF0LA_0RA---_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LC_1LE0RD_1LF0RA_0LA---_1RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_97 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RC_1RE0LD_1RF1RA_0RA---_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LC_1LE0RD_1LF1LA_0LA---_1RA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_062_98 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RE0RD_1RA0LB_---1RF_1LA0RA_0LF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LE0LD_1LA0RB_---1LF_1RA0LA_0RF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_062_99 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LA1LD_---1RF_1RA0RF_0LD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE0RD_1RA1RD_---1LF_1LA0LF_0RD0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
