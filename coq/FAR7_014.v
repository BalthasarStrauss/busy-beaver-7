(* FAR7_014.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 14/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (17%uint63, 3%uint63); (36%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (31%uint63, 11%uint63); (33%uint63, 12%uint63); (36%uint63, 27%uint63); (51%uint63, 13%uint63); (55%uint63, 14%uint63); (36%uint63, 15%uint63); (36%uint63, 16%uint63); (36%uint63, 18%uint63); (36%uint63, 19%uint63); (6%uint63, 26%uint63); (36%uint63, 34%uint63); (36%uint63, 35%uint63); (46%uint63, 22%uint63); (47%uint63, 23%uint63); (55%uint63, 24%uint63); (55%uint63, 25%uint63); (36%uint63, 28%uint63); (36%uint63, 29%uint63); (33%uint63, 48%uint63); (36%uint63, 56%uint63); (36%uint63, 30%uint63); (36%uint63, 32%uint63); (36%uint63, 42%uint63); (6%uint63, 20%uint63); (36%uint63, 43%uint63); (6%uint63, 21%uint63); (36%uint63, 57%uint63); (36%uint63, 59%uint63); (6%uint63, 37%uint63); (33%uint63, 49%uint63); (47%uint63, 40%uint63); (47%uint63, 41%uint63); (55%uint63, 44%uint63); (55%uint63, 45%uint63); (36%uint63, 59%uint63); (36%uint63, 59%uint63); (36%uint63, 50%uint63); (36%uint63, 54%uint63); (6%uint63, 38%uint63); (6%uint63, 39%uint63); (55%uint63, 14%uint63); (55%uint63, 14%uint63); (36%uint63, 62%uint63); (6%uint63, 26%uint63); (47%uint63, 58%uint63); (47%uint63, 60%uint63); (36%uint63, 62%uint63); (6%uint63, 26%uint63); (36%uint63, 56%uint63); (36%uint63, 56%uint63); (55%uint63, 45%uint63); (36%uint63, 56%uint63); (55%uint63, 45%uint63); (55%uint63, 25%uint63); (36%uint63, 43%uint63); (55%uint63, 25%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (23%uint63, 4%uint63); (3%uint63, 6%uint63); (24%uint63, 5%uint63); (12%uint63, 7%uint63); (13%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (24%uint63, 17%uint63); (24%uint63, 18%uint63); (24%uint63, 19%uint63); (48%uint63, 43%uint63); (50%uint63, 45%uint63); (56%uint63, 47%uint63); (57%uint63, 51%uint63); (59%uint63, 52%uint63); (14%uint63, 20%uint63); (15%uint63, 21%uint63); (16%uint63, 22%uint63); (32%uint63, 6%uint63); (35%uint63, 6%uint63); (38%uint63, 6%uint63); (23%uint63, 4%uint63); (23%uint63, 4%uint63); (24%uint63, 31%uint63); (24%uint63, 34%uint63); (59%uint63, 62%uint63); (55%uint63, 6%uint63); (59%uint63, 62%uint63); (58%uint63, 6%uint63); (27%uint63, 28%uint63); (24%uint63, 19%uint63); (24%uint63, 41%uint63); (29%uint63, 30%uint63); (24%uint63, 19%uint63); (24%uint63, 42%uint63); (24%uint63, 42%uint63); (24%uint63, 19%uint63); (59%uint63, 62%uint63); (58%uint63, 6%uint63); (39%uint63, 40%uint63); (39%uint63, 40%uint63); (13%uint63, 44%uint63); (25%uint63, 6%uint63); (13%uint63, 46%uint63); (26%uint63, 6%uint63); (13%uint63, 49%uint63); (23%uint63, 4%uint63); (33%uint63, 6%uint63); (23%uint63, 4%uint63); (13%uint63, 53%uint63); (13%uint63, 54%uint63); (36%uint63, 6%uint63); (37%uint63, 6%uint63); (24%uint63, 19%uint63); (23%uint63, 4%uint63); (23%uint63, 4%uint63); (24%uint63, 19%uint63); (23%uint63, 4%uint63); (59%uint63, 52%uint63); (59%uint63, 52%uint63); (13%uint63, 54%uint63); (59%uint63, 52%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 6%uint63); (3%uint63, 22%uint63); (23%uint63, 7%uint63); (24%uint63, 9%uint63); (25%uint63, 10%uint63); (4%uint63, 33%uint63); (5%uint63, 34%uint63); (28%uint63, 16%uint63); (8%uint63, 35%uint63); (11%uint63, 36%uint63); (30%uint63, 17%uint63); (31%uint63, 18%uint63); (32%uint63, 19%uint63); (37%uint63, 20%uint63); (37%uint63, 20%uint63); (12%uint63, 36%uint63); (13%uint63, 36%uint63); (14%uint63, 36%uint63); (15%uint63, 36%uint63); (15%uint63, 36%uint63); (21%uint63, 6%uint63); (26%uint63, 22%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (23%uint63, 46%uint63); (25%uint63, 29%uint63); (21%uint63, 6%uint63); (11%uint63, 56%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (48%uint63, 22%uint63); (49%uint63, 22%uint63); (50%uint63, 22%uint63); (51%uint63, 22%uint63); (21%uint63, 6%uint63); (11%uint63, 58%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (11%uint63, 60%uint63); (25%uint63, 38%uint63); (25%uint63, 39%uint63); (25%uint63, 40%uint63); (25%uint63, 41%uint63); (27%uint63, 34%uint63); (25%uint63, 41%uint63); (23%uint63, 52%uint63); (23%uint63, 53%uint63); (23%uint63, 54%uint63); (23%uint63, 55%uint63); (42%uint63, 34%uint63); (43%uint63, 34%uint63); (44%uint63, 34%uint63); (45%uint63, 34%uint63); (57%uint63, 22%uint63); (23%uint63, 63%uint63); (61%uint63, 22%uint63); (62%uint63, 22%uint63); (62%uint63, 22%uint63); (23%uint63, 63%uint63); (23%uint63, 63%uint63); (47%uint63, 34%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 5%uint63); (21%uint63, 10%uint63); (22%uint63, 11%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (2%uint63, 30%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (3%uint63, 33%uint63); (4%uint63, 34%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (6%uint63, 35%uint63); (7%uint63, 36%uint63); (8%uint63, 48%uint63); (9%uint63, 50%uint63); (12%uint63, 51%uint63); (13%uint63, 52%uint63); (13%uint63, 52%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (21%uint63, 10%uint63); (31%uint63, 39%uint63); (22%uint63, 38%uint63); (58%uint63, 37%uint63); (44%uint63, 39%uint63); (45%uint63, 39%uint63); (46%uint63, 39%uint63); (47%uint63, 39%uint63); (59%uint63, 36%uint63); (32%uint63, 34%uint63); (53%uint63, 39%uint63); (58%uint63, 54%uint63); (58%uint63, 55%uint63); (58%uint63, 56%uint63); (58%uint63, 57%uint63); (22%uint63, 60%uint63); (22%uint63, 61%uint63); (22%uint63, 62%uint63); (22%uint63, 63%uint63); (47%uint63, 39%uint63); (58%uint63, 57%uint63); (47%uint63, 39%uint63); (47%uint63, 39%uint63); (47%uint63, 39%uint63); (22%uint63, 38%uint63); (59%uint63, 36%uint63); (59%uint63, 36%uint63); (59%uint63, 36%uint63); (59%uint63, 36%uint63); (21%uint63, 10%uint63); (26%uint63, 17%uint63); (40%uint63, 34%uint63); (41%uint63, 34%uint63); (42%uint63, 34%uint63); (43%uint63, 34%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (8%uint63, 22%uint63); (9%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (10%uint63, 24%uint63); (11%uint63, 25%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (15%uint63, 61%uint63); (16%uint63, 62%uint63); (18%uint63, 63%uint63); (4%uint63, 14%uint63); (4%uint63, 17%uint63); (20%uint63, 63%uint63); (4%uint63, 19%uint63); (20%uint63, 63%uint63); (4%uint63, 19%uint63); (42%uint63, 60%uint63); (44%uint63, 60%uint63); (45%uint63, 60%uint63); (46%uint63, 60%uint63); (47%uint63, 60%uint63); (43%uint63, 23%uint63); (48%uint63, 32%uint63); (49%uint63, 23%uint63); (50%uint63, 23%uint63); (51%uint63, 23%uint63); (52%uint63, 23%uint63); (56%uint63, 60%uint63); (58%uint63, 60%uint63); (59%uint63, 60%uint63); (59%uint63, 60%uint63); (57%uint63, 23%uint63); (57%uint63, 23%uint63); (53%uint63, 33%uint63); (54%uint63, 34%uint63); (55%uint63, 35%uint63); (55%uint63, 35%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (4%uint63, 13%uint63); (4%uint63, 38%uint63); (4%uint63, 39%uint63); (4%uint63, 40%uint63); (4%uint63, 41%uint63); (4%uint63, 13%uint63); (4%uint63, 13%uint63); (4%uint63, 13%uint63); (4%uint63, 36%uint63); (4%uint63, 41%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (42%uint63, 60%uint63); (47%uint63, 60%uint63); (47%uint63, 60%uint63); (47%uint63, 60%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 25%uint63); (23%uint63, 9%uint63); (24%uint63, 11%uint63); (4%uint63, 34%uint63); (5%uint63, 35%uint63); (28%uint63, 16%uint63); (8%uint63, 36%uint63); (29%uint63, 17%uint63); (10%uint63, 37%uint63); (31%uint63, 18%uint63); (32%uint63, 19%uint63); (33%uint63, 20%uint63); (33%uint63, 20%uint63); (12%uint63, 37%uint63); (13%uint63, 37%uint63); (14%uint63, 37%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (26%uint63, 25%uint63); (22%uint63, 46%uint63); (24%uint63, 30%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (10%uint63, 56%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (48%uint63, 25%uint63); (49%uint63, 25%uint63); (50%uint63, 25%uint63); (51%uint63, 25%uint63); (24%uint63, 42%uint63); (24%uint63, 43%uint63); (24%uint63, 44%uint63); (24%uint63, 45%uint63); (10%uint63, 57%uint63); (10%uint63, 58%uint63); (10%uint63, 59%uint63); (10%uint63, 59%uint63); (27%uint63, 35%uint63); (24%uint63, 45%uint63); (22%uint63, 52%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (38%uint63, 35%uint63); (39%uint63, 35%uint63); (40%uint63, 35%uint63); (41%uint63, 35%uint63); (60%uint63, 25%uint63); (61%uint63, 25%uint63); (62%uint63, 25%uint63); (62%uint63, 25%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (47%uint63, 35%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (46%uint63, 4%uint63); (50%uint63, 5%uint63); (15%uint63, 7%uint63); (16%uint63, 9%uint63); (8%uint63, 6%uint63); (10%uint63, 6%uint63); (50%uint63, 12%uint63); (11%uint63, 6%uint63); (50%uint63, 13%uint63); (50%uint63, 14%uint63); (17%uint63, 25%uint63); (19%uint63, 26%uint63); (20%uint63, 27%uint63); (63%uint63, 53%uint63); (63%uint63, 55%uint63); (63%uint63, 56%uint63); (50%uint63, 29%uint63); (63%uint63, 57%uint63); (63%uint63, 58%uint63); (50%uint63, 30%uint63); (50%uint63, 33%uint63); (50%uint63, 35%uint63); (50%uint63, 35%uint63); (37%uint63, 6%uint63); (38%uint63, 6%uint63); (39%uint63, 6%uint63); (18%uint63, 6%uint63); (59%uint63, 40%uint63); (60%uint63, 41%uint63); (21%uint63, 6%uint63); (22%uint63, 6%uint63); (61%uint63, 42%uint63); (23%uint63, 6%uint63); (61%uint63, 42%uint63); (24%uint63, 6%uint63); (50%uint63, 43%uint63); (50%uint63, 44%uint63); (50%uint63, 48%uint63); (45%uint63, 6%uint63); (47%uint63, 6%uint63); (47%uint63, 6%uint63); (51%uint63, 27%uint63); (52%uint63, 27%uint63); (50%uint63, 49%uint63); (46%uint63, 4%uint63); (50%uint63, 49%uint63); (54%uint63, 27%uint63); (54%uint63, 27%uint63); (46%uint63, 4%uint63); (63%uint63, 58%uint63); (63%uint63, 58%uint63); (16%uint63, 28%uint63); (63%uint63, 58%uint63); (16%uint63, 31%uint63); (16%uint63, 32%uint63); (16%uint63, 34%uint63); (16%uint63, 36%uint63); (63%uint63, 58%uint63); (63%uint63, 58%uint63); (63%uint63, 58%uint63); (24%uint63, 6%uint63); (46%uint63, 4%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 57%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 40%uint63); (58%uint63, 21%uint63); (2%uint63, 52%uint63); (59%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (2%uint63, 53%uint63); (59%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (39%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (47%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (39%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 55%uint63); (43%uint63, 21%uint63); (2%uint63, 55%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (19%uint63, 21%uint63); (2%uint63, 50%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (59%uint63, 21%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 50%uint63); (41%uint63, 21%uint63); (2%uint63, 54%uint63); (60%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (42%uint63, 21%uint63); (62%uint63, 21%uint63); (43%uint63, 21%uint63); (62%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 38%uint63); (49%uint63, 21%uint63); (2%uint63, 38%uint63); (51%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (50%uint63, 4%uint63); (51%uint63, 5%uint63); (12%uint63, 7%uint63); (13%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (51%uint63, 14%uint63); (51%uint63, 15%uint63); (51%uint63, 16%uint63); (53%uint63, 20%uint63); (57%uint63, 25%uint63); (18%uint63, 36%uint63); (19%uint63, 39%uint63); (22%uint63, 41%uint63); (27%uint63, 48%uint63); (60%uint63, 30%uint63); (61%uint63, 31%uint63); (62%uint63, 21%uint63); (24%uint63, 6%uint63); (63%uint63, 33%uint63); (29%uint63, 49%uint63); (51%uint63, 17%uint63); (62%uint63, 26%uint63); (28%uint63, 6%uint63); (63%uint63, 42%uint63); (51%uint63, 23%uint63); (63%uint63, 47%uint63); (62%uint63, 32%uint63); (62%uint63, 34%uint63); (37%uint63, 6%uint63); (62%uint63, 35%uint63); (38%uint63, 6%uint63); (40%uint63, 6%uint63); (54%uint63, 6%uint63); (51%uint63, 44%uint63); (51%uint63, 45%uint63); (55%uint63, 6%uint63); (51%uint63, 45%uint63); (56%uint63, 6%uint63); (62%uint63, 46%uint63); (63%uint63, 47%uint63); (43%uint63, 52%uint63); (43%uint63, 52%uint63); (40%uint63, 6%uint63); (62%uint63, 46%uint63); (58%uint63, 6%uint63); (59%uint63, 6%uint63); (50%uint63, 4%uint63); (50%uint63, 4%uint63); (59%uint63, 6%uint63); (50%uint63, 4%uint63); (51%uint63, 16%uint63); (51%uint63, 16%uint63); (51%uint63, 16%uint63); (50%uint63, 4%uint63); (51%uint63, 16%uint63); (51%uint63, 16%uint63); (50%uint63, 4%uint63); (50%uint63, 4%uint63); (57%uint63, 25%uint63); (50%uint63, 4%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (36%uint63, 9%uint63); (57%uint63, 10%uint63); (57%uint63, 10%uint63); (19%uint63, 29%uint63); (20%uint63, 29%uint63); (21%uint63, 29%uint63); (22%uint63, 29%uint63); (26%uint63, 29%uint63); (28%uint63, 29%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (19%uint63, 47%uint63); (19%uint63, 48%uint63); (19%uint63, 49%uint63); (19%uint63, 50%uint63); (18%uint63, 59%uint63); (18%uint63, 60%uint63); (18%uint63, 60%uint63); (19%uint63, 55%uint63); (13%uint63, 32%uint63); (19%uint63, 56%uint63); (12%uint63, 27%uint63); (16%uint63, 31%uint63); (61%uint63, 23%uint63); (14%uint63, 41%uint63); (62%uint63, 24%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (37%uint63, 29%uint63); (19%uint63, 56%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (15%uint63, 30%uint63); (13%uint63, 32%uint63); (16%uint63, 33%uint63); (16%uint63, 34%uint63); (16%uint63, 35%uint63); (16%uint63, 35%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 42%uint63); (19%uint63, 56%uint63); (19%uint63, 56%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (12%uint63, 53%uint63); (12%uint63, 54%uint63); (37%uint63, 29%uint63); (13%uint63, 32%uint63); (36%uint63, 9%uint63); (36%uint63, 9%uint63); (51%uint63, 29%uint63); (52%uint63, 29%uint63); (52%uint63, 29%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_014_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RA0RE_1RG1RF_0LD1LC_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LA0LE_1LG1LF_0RD1RC_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RA1RE_0RF0RA_---0RG_1LB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LA1LE_0LF0LA_---0LG_1RB0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RA1RE_0RF0RA_---0RG_1LB1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LA1LE_0LF0LA_---0LG_1RB1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RA1RE_0RF0RA_---0RG_1RG1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LA1LE_0LF0LA_---0LG_1LG1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RF0RE_1RB0LB_0RG1LA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LF0LE_1LB0RB_0LG1RA_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RF0RE_1RB0LB_0RG1LE_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LF0LE_1LB0RB_0LG1RE_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RF0RE_1RE0RC_1LF0LG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LF0LE_1LE0LC_1RF0RG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_1RF0RE_1RB0LB_1RG0RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_1LF0LE_1LB0RB_1LG0LD_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD0LG_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD0LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LG_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RG_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LG_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LG_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC0RF_1RD1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC0LF_1LD1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0LB_1RE0RA_0LC1RF_0LF0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0RB_1LE0LA_0RC1LF_0RF0LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_15 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE1LD_0LC0LE_0RF0RG_1RA1LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1LE1RD_0RC0RE_0LF0LG_1LA1RA_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RF0LD_1RE1RG_1RF0RE_0RA1RA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LD_1LF0RD_1LE1LG_1LF0LE_0LA1LA_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0LC_1LE0RG_1RF0LB_---0RA_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD0RC_1RE0LG_1LF0RB_---0LA_1LD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_18 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_0LB0RG_0RA1RF_0LB1RD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_0RB0LG_0LA1LF_0RB1LD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_0LB0RG_0RA1RF_0LF1RD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_0RB0LG_0LA1LF_0RF1LD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0RD_1LF1RE_1RC0RG_0RF0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0LD_1RF1LE_1LC0LG_0LF0RB_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_0RD1LB_0RA1RF_0RG0LG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_0LD1RB_0LA1LF_0LG0RG_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_0RD1LB_0RA1RF_0RG0RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_0LD1RB_0LA1LF_0LG0LA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LC1LB_0RA1RF_0RG0LG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RC1RB_0LA1LF_0LG0RG_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LC1LB_0RA1RF_0RG0RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RC1RB_0LA1LF_0LG0LA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_25 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_1LE0RE_1RF0LB_---0RG_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_1RE0LE_1LF0RB_---0LG_0LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_26 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RA0LD_1LA0LA_0RF0RG_1LF0RB_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LA0RD_1RA0RA_0LF0LG_1RF0LB_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_27 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD0LB_0LE1LA_0RF1RE_0LB1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD0RB_0RE1RA_0LF1LE_0RB1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_28 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF0LD_1LA0LE_1LC0RG_0RB0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LF0RD_1RA0RE_1RC0LG_0LB0LA_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_29 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF1LD_1LA1LB_---0RA_0RG0RE_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LF1RD_1RA1RB_---0LA_0LG0LE_1LD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_30 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF1LD_1LA1LB_---0RA_0RG1RD_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LF1RD_1RA1RB_---0LA_0LG1LD_1LD0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_31 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LB_1RE1LF_0RF1RG_0RA1RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RB_1LE1RF_0LF1LG_0LA1LE_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_32 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LB_1RE1RG_0RF1LB_0RA1RD_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RB_1LE1LG_0LF1RB_0LA1LD_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_33 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LB0RE_0RA0LC_---1RG_1RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RB0LE_0LA0RC_---1LG_1LD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_34 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LB1RA_0RA1LE_---1RG_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RB1LA_0LA1RE_---1LG_0LE1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_35 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG1LD_1RE1LF_---1RA_1RA0RG_0RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG1RD_1LE1RF_---1LA_1LA0LG_0LD1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_36 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RB0RF_0RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LB0LF_0LG1LA_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_37 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RB0RF_0RG1RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LB0LF_0LG1LA_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_38 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LB0LF_0LG1LA_---1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_39 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RE0RF_0RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LE0LF_0LG1LA_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_40 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RE0RF_0RG1RA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LE0LF_0LG1LA_---0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_41 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_1LE0LB_0RE0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_1RE0RB_0LE0LF_0LG1LA_---1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_42 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD0LD_1LE0RA_1LA0RG_---1RD_1RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD0RD_1RE0LA_1RA0LG_---1LD_1LE1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_43 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LB0RG_1LA1LC_---1RD_0RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RB0LG_1RA1RC_---1LD_0LA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_44 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE0LD_1LB0LB_1RA0LA_0LD1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE0RD_1RB0RB_1LA0RA_0RD1LG_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_45 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE0LD_1LB0LB_1RA0LA_1LG1RG_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE0RD_1RB0RB_1LA0RA_1RG1LG_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_46 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC0LB_0RA0LE_0RG1RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC0RB_0LA0RE_0LG1LC_---0RC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_47 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC0LB_0RA0LE_0RG1RC_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC0RB_0LA0RE_0LG1LC_---1RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_48 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC0LB_0RA0LE_1RG1RC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC0RB_0LA0RE_1LG1LC_---0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_49 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC0LB_0RA1LC_0RA1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC0RB_0LA1RC_0LA1LG_0LD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_50 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_1LB1LA_1RD0RA_0RG0RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_1RB1RA_1LD0LA_0LG0LA_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_51 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_1LB1LA_1RD1RA_0RG0RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_1RB1RA_1LD1LA_0LG0LA_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_52 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_53 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_54 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE0LC_1RF1LF_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE0RC_1LF1RF_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_55 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_56 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_57 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0RG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_58 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0LA_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_59 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1LD_0RA0RF_1RA1LC_1LF1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1RD_0LA0LF_1LA1RC_1RF1LD_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_60 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1LD_0RA0RF_1RA1LC_1RD1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1RD_0LA0LF_1LA1RC_1LD1LD_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_014_61 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA0RD_0LB0LE_0RF---_1RG1RC_1RC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA0LD_0RB0RE_0LF---_1LG1LC_1LC1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_62 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1LD_1LE0LB_0RF0RG_---0RG_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA1RD_1RE0RB_0LF0LG_---0LG_0LE1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_63 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1LD_1LE0LB_0RF0RG_---0RG_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA1RD_1RE0RB_0LF0LG_---0LG_0LF1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_64 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1LD_1LE0LB_0RF0RG_---1LG_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA1RD_1RE0RB_0LF0LG_---1RG_0LE1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_65 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RD0LB_0RE1LA_0LB1RF_0RB---_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LD0RB_0LE1RA_0RB1LF_0LB---_0LE1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_66 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_0LB0LC_0LB1RF_1RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE0RD_0RB0RC_0RB1LF_1LG---_0LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_67 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LC0LF_1RF1LD_0RA0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RC0RF_1LF1RD_0LA0LE_0RD---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_68 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LC0LF_1RF1RD_0RA0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RC0RF_1LF1LD_0LA0LE_0RD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_69 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LE0LF_1RF1LD_0RA0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RE0RF_1LF1RD_0LA0LE_0RD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_70 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_1LB0RD_0RD0RF_1RD1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_1RB0LD_0LD0LF_1LD1LE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_71 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_1LB1LA_1RD1RF_---0LC_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_1RB1RA_1LD1LF_---0RC_0LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_72 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RF0RD_1RC1LA_1RB0LD_1RE1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1RE_0LF0LD_1LC1RA_1LB0RD_1LE1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_73 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA1LD_0RA0RF_0RA1RF_1RE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA1RD_0LA0LF_0LA1LF_1LE1LG_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_74 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA1LD_0RB0RF_0RA1RF_1RE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA1RD_0LB0LF_0LA1LF_1LE1LG_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_75 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LA1LD_0LE0RF_0RB0LD_1RG1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RA1RD_0RE0LF_0LB0RD_1LG1LE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_76 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_1RG0RE_---1RF_1RD0RF_1RB1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_1LG0LE_---1LF_1LD0LF_1LB1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_77 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA0RD_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_78 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA0RC_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA0LC_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_79 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA0RD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA0LD_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_80 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA0RE_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA0LE_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_81 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA1RA_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_82 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA1LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA1RD_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_83 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA1RB_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA1LB_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_84 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA1RE_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA1LE_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_85 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1LA1RG_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1RA1LG_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_86 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE0LD_1RD1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE0RD_1LD1RA_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_87 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LF0LD_0LE1RD_1LA0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RF0RD_0RE1LD_1RA0RD_1LB0LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_88 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LA0RD_0LB1RE_1RC0RF_1RG---_0RB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LC_1RA0LD_0RB1LE_1LC0LF_1LG---_0LB1LG") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_89 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF0LD_1RE0RB_0RC1RG_0LD1LD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF0RD_1LE0LB_0LC1LG_0RD1RD_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_90 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF0LD_1RE0RB_0RC1RG_0RG1LD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF0RD_1LE0LB_0LC1LG_0LG1RD_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_91 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB0LD_1RA1LE_1RG1RF_---0LA_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB0RD_1LA1RE_1LG1LF_---0RA_0LA0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_92 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE1LD_1LC1RA_1LB0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE1RD_1RC1LA_1RB0LF_---1LG_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_93 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE1LD_1LC1RA_1RA0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE1RD_1RC1LA_1LA0LF_---1LG_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_014_94 : ~halts (TM_from_str "1RB0LC_1LC1RE_---1LD_0LE1LF_1RA1RB_1RG0LD_0RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_---1RD_0RE1RF_1LA1LB_1LG0RD_0LC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_95 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LB_1LA0LD_1LF0RG_1RB0RF_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RB_1RA0RD_1RF0LG_1LB0LF_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_014_96 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LB_1LA0RF_0RB---_1RG1LF_0RC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RB_1RA0LF_0LB---_1LG1RF_0LC1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_014_97 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0LD_1LC1LA_1RF0RG_0RD1RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RE0RD_1RC1RA_1LF0LG_0LD1LA_0LF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_98 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE1LD_0LC0LE_0RF0RG_1RA1LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RE1RD_0RC0RE_0LF0LG_1LA1RA_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_014_99 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA0LD_0RD1LA_1RF---_1RG0LD_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA0RD_0LD1RA_1LF---_1LG0RD_1LB0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
