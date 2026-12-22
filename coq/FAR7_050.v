(* FAR7_050.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 50/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 9%uint63); (17%uint63, 11%uint63); (2%uint63, 57%uint63); (3%uint63, 58%uint63); (47%uint63, 18%uint63); (48%uint63, 19%uint63); (49%uint63, 20%uint63); (24%uint63, 59%uint63); (51%uint63, 21%uint63); (26%uint63, 59%uint63); (53%uint63, 22%uint63); (55%uint63, 23%uint63); (55%uint63, 23%uint63); (60%uint63, 37%uint63); (61%uint63, 38%uint63); (62%uint63, 39%uint63); (32%uint63, 59%uint63); (33%uint63, 59%uint63); (34%uint63, 59%uint63); (35%uint63, 59%uint63); (36%uint63, 59%uint63); (36%uint63, 59%uint63); (25%uint63, 45%uint63); (63%uint63, 40%uint63); (27%uint63, 46%uint63); (63%uint63, 41%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (63%uint63, 44%uint63); (28%uint63, 50%uint63); (29%uint63, 52%uint63); (30%uint63, 54%uint63); (31%uint63, 56%uint63); (31%uint63, 56%uint63); (6%uint63, 58%uint63); (7%uint63, 58%uint63); (8%uint63, 58%uint63); (10%uint63, 58%uint63); (12%uint63, 58%uint63); (13%uint63, 58%uint63); (14%uint63, 58%uint63); (14%uint63, 58%uint63); (26%uint63, 59%uint63); (26%uint63, 59%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (26%uint63, 59%uint63); (62%uint63, 39%uint63); (26%uint63, 59%uint63); (62%uint63, 39%uint63); (26%uint63, 59%uint63); (62%uint63, 39%uint63); (26%uint63, 59%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (60%uint63, 37%uint63); (60%uint63, 37%uint63); (60%uint63, 37%uint63); (60%uint63, 37%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (21%uint63, 12%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (2%uint63, 43%uint63); (3%uint63, 43%uint63); (4%uint63, 43%uint63); (5%uint63, 43%uint63); (6%uint63, 43%uint63); (7%uint63, 43%uint63); (8%uint63, 43%uint63); (9%uint63, 43%uint63); (10%uint63, 43%uint63); (10%uint63, 43%uint63); (30%uint63, 40%uint63); (31%uint63, 41%uint63); (32%uint63, 46%uint63); (33%uint63, 47%uint63); (34%uint63, 48%uint63); (35%uint63, 49%uint63); (36%uint63, 50%uint63); (37%uint63, 52%uint63); (37%uint63, 52%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (30%uint63, 40%uint63); (23%uint63, 60%uint63); (23%uint63, 62%uint63); (38%uint63, 43%uint63); (39%uint63, 43%uint63); (59%uint63, 13%uint63); (42%uint63, 43%uint63); (27%uint63, 18%uint63); (27%uint63, 18%uint63); (51%uint63, 43%uint63); (53%uint63, 43%uint63); (54%uint63, 43%uint63); (55%uint63, 43%uint63); (56%uint63, 43%uint63); (23%uint63, 62%uint63); (56%uint63, 43%uint63); (23%uint63, 62%uint63); (23%uint63, 62%uint63); (23%uint63, 62%uint63); (23%uint63, 62%uint63); (29%uint63, 20%uint63); (25%uint63, 16%uint63); (31%uint63, 41%uint63); (58%uint63, 43%uint63); (25%uint63, 16%uint63); (61%uint63, 43%uint63); (59%uint63, 13%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 22%uint63); (2%uint63, 5%uint63); (8%uint63, 23%uint63); (2%uint63, 7%uint63); (10%uint63, 24%uint63); (2%uint63, 9%uint63); (12%uint63, 28%uint63); (2%uint63, 11%uint63); (14%uint63, 34%uint63); (2%uint63, 13%uint63); (16%uint63, 36%uint63); (2%uint63, 15%uint63); (18%uint63, 39%uint63); (2%uint63, 17%uint63); (20%uint63, 42%uint63); (2%uint63, 19%uint63); (20%uint63, 42%uint63); (2%uint63, 19%uint63); (25%uint63, 21%uint63); (26%uint63, 21%uint63); (27%uint63, 21%uint63); (30%uint63, 21%uint63); (2%uint63, 29%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (33%uint63, 21%uint63); (45%uint63, 23%uint63); (2%uint63, 35%uint63); (48%uint63, 23%uint63); (49%uint63, 23%uint63); (2%uint63, 37%uint63); (38%uint63, 21%uint63); (59%uint63, 23%uint63); (40%uint63, 21%uint63); (63%uint63, 23%uint63); (2%uint63, 47%uint63); (43%uint63, 21%uint63); (2%uint63, 50%uint63); (54%uint63, 28%uint63); (43%uint63, 21%uint63); (2%uint63, 50%uint63); (56%uint63, 28%uint63); (2%uint63, 41%uint63); (58%uint63, 28%uint63); (63%uint63, 23%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (63%uint63, 23%uint63); (60%uint63, 36%uint63); (62%uint63, 36%uint63); (62%uint63, 36%uint63); (2%uint63, 51%uint63); (61%uint63, 28%uint63); (2%uint63, 52%uint63); (61%uint63, 28%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 17%uint63); (2%uint63, 53%uint63); (2%uint63, 17%uint63); (2%uint63, 57%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (10%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (30%uint63, 2%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (39%uint63, 3%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (39%uint63, 4%uint63); (39%uint63, 6%uint63); (39%uint63, 7%uint63); (39%uint63, 8%uint63); (39%uint63, 9%uint63); (39%uint63, 11%uint63); (39%uint63, 12%uint63); (39%uint63, 12%uint63); (36%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (38%uint63, 31%uint63); (34%uint63, 22%uint63); (44%uint63, 28%uint63); (35%uint63, 24%uint63); (39%uint63, 33%uint63); (39%uint63, 37%uint63); (58%uint63, 3%uint63); (40%uint63, 26%uint63); (59%uint63, 41%uint63); (61%uint63, 42%uint63); (39%uint63, 32%uint63); (53%uint63, 22%uint63); (49%uint63, 22%uint63); (58%uint63, 3%uint63); (39%uint63, 12%uint63); (58%uint63, 3%uint63); (44%uint63, 28%uint63); (44%uint63, 28%uint63); (50%uint63, 24%uint63); (39%uint63, 48%uint63); (39%uint63, 52%uint63); (55%uint63, 24%uint63); (40%uint63, 26%uint63); (39%uint63, 51%uint63); (58%uint63, 3%uint63); (39%uint63, 57%uint63); (58%uint63, 3%uint63); (63%uint63, 26%uint63); (61%uint63, 42%uint63); (59%uint63, 41%uint63); (53%uint63, 22%uint63); (59%uint63, 60%uint63); (58%uint63, 3%uint63); (39%uint63, 46%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (9%uint63, 3%uint63); (25%uint63, 4%uint63); (27%uint63, 6%uint63); (15%uint63, 7%uint63); (28%uint63, 11%uint63); (8%uint63, 10%uint63); (16%uint63, 61%uint63); (17%uint63, 63%uint63); (9%uint63, 26%uint63); (29%uint63, 45%uint63); (9%uint63, 31%uint63); (9%uint63, 32%uint63); (9%uint63, 33%uint63); (15%uint63, 18%uint63); (15%uint63, 19%uint63); (15%uint63, 20%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (8%uint63, 14%uint63); (9%uint63, 52%uint63); (9%uint63, 53%uint63); (9%uint63, 54%uint63); (9%uint63, 54%uint63); (34%uint63, 63%uint63); (25%uint63, 30%uint63); (35%uint63, 63%uint63); (36%uint63, 63%uint63); (37%uint63, 63%uint63); (27%uint63, 55%uint63); (25%uint63, 38%uint63); (25%uint63, 39%uint63); (25%uint63, 40%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (27%uint63, 57%uint63); (27%uint63, 58%uint63); (27%uint63, 60%uint63); (8%uint63, 21%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (8%uint63, 24%uint63); (29%uint63, 62%uint63); (47%uint63, 63%uint63); (15%uint63, 51%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (15%uint63, 51%uint63); (8%uint63, 24%uint63); (25%uint63, 56%uint63); (25%uint63, 59%uint63); (25%uint63, 59%uint63); (28%uint63, 11%uint63); (27%uint63, 60%uint63); (28%uint63, 11%uint63); (28%uint63, 11%uint63); (27%uint63, 60%uint63); (28%uint63, 11%uint63); (8%uint63, 10%uint63); (29%uint63, 62%uint63); (8%uint63, 10%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (19%uint63, 3%uint63); (20%uint63, 4%uint63); (39%uint63, 9%uint63); (21%uint63, 10%uint63); (22%uint63, 11%uint63); (7%uint63, 5%uint63); (7%uint63, 6%uint63); (41%uint63, 12%uint63); (19%uint63, 15%uint63); (19%uint63, 16%uint63); (41%uint63, 23%uint63); (46%uint63, 49%uint63); (47%uint63, 50%uint63); (40%uint63, 24%uint63); (42%uint63, 25%uint63); (51%uint63, 26%uint63); (52%uint63, 27%uint63); (7%uint63, 17%uint63); (7%uint63, 18%uint63); (7%uint63, 13%uint63); (7%uint63, 14%uint63); (41%uint63, 32%uint63); (39%uint63, 35%uint63); (39%uint63, 36%uint63); (19%uint63, 43%uint63); (19%uint63, 44%uint63); (42%uint63, 25%uint63); (42%uint63, 25%uint63); (47%uint63, 50%uint63); (47%uint63, 50%uint63); (41%uint63, 53%uint63); (52%uint63, 58%uint63); (52%uint63, 59%uint63); (41%uint63, 60%uint63); (41%uint63, 62%uint63); (47%uint63, 50%uint63); (47%uint63, 50%uint63); (7%uint63, 45%uint63); (7%uint63, 33%uint63); (7%uint63, 48%uint63); (7%uint63, 34%uint63); (42%uint63, 54%uint63); (42%uint63, 55%uint63); (52%uint63, 56%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (52%uint63, 57%uint63); (19%uint63, 28%uint63); (19%uint63, 29%uint63); (7%uint63, 37%uint63); (7%uint63, 38%uint63); (41%uint63, 53%uint63); (39%uint63, 36%uint63); (39%uint63, 36%uint63); (19%uint63, 44%uint63); (19%uint63, 44%uint63); (19%uint63, 44%uint63); (19%uint63, 44%uint63); (41%uint63, 23%uint63); (42%uint63, 25%uint63); (41%uint63, 23%uint63); (42%uint63, 25%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 10%uint63); (14%uint63, 5%uint63); (6%uint63, 13%uint63); (51%uint63, 46%uint63); (14%uint63, 15%uint63); (53%uint63, 9%uint63); (20%uint63, 34%uint63); (12%uint63, 25%uint63); (8%uint63, 10%uint63); (21%uint63, 54%uint63); (14%uint63, 16%uint63); (11%uint63, 10%uint63); (53%uint63, 17%uint63); (51%uint63, 52%uint63); (51%uint63, 55%uint63); (23%uint63, 48%uint63); (28%uint63, 49%uint63); (32%uint63, 50%uint63); (53%uint63, 18%uint63); (53%uint63, 19%uint63); (21%uint63, 54%uint63); (14%uint63, 30%uint63); (21%uint63, 54%uint63); (35%uint63, 10%uint63); (21%uint63, 54%uint63); (39%uint63, 60%uint63); (14%uint63, 33%uint63); (40%uint63, 62%uint63); (51%uint63, 55%uint63); (41%uint63, 63%uint63); (14%uint63, 36%uint63); (51%uint63, 55%uint63); (51%uint63, 46%uint63); (21%uint63, 54%uint63); (51%uint63, 55%uint63); (51%uint63, 55%uint63); (51%uint63, 55%uint63); (14%uint63, 37%uint63); (14%uint63, 38%uint63); (14%uint63, 38%uint63); (47%uint63, 25%uint63); (21%uint63, 54%uint63); (21%uint63, 54%uint63); (21%uint63, 54%uint63); (22%uint63, 10%uint63); (14%uint63, 16%uint63); (56%uint63, 10%uint63); (57%uint63, 10%uint63); (58%uint63, 10%uint63); (14%uint63, 15%uint63); (24%uint63, 10%uint63); (53%uint63, 42%uint63); (51%uint63, 46%uint63); (26%uint63, 10%uint63); (21%uint63, 54%uint63); (21%uint63, 54%uint63); (21%uint63, 54%uint63); (41%uint63, 63%uint63); (58%uint63, 10%uint63); (47%uint63, 25%uint63); (58%uint63, 10%uint63); (58%uint63, 10%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 3%uint63); (5%uint63, 6%uint63); (11%uint63, 4%uint63); (16%uint63, 10%uint63); (29%uint63, 8%uint63); (34%uint63, 12%uint63); (9%uint63, 55%uint63); (48%uint63, 15%uint63); (30%uint63, 13%uint63); (24%uint63, 18%uint63); (14%uint63, 60%uint63); (40%uint63, 17%uint63); (59%uint63, 23%uint63); (52%uint63, 21%uint63); (41%uint63, 20%uint63); (19%uint63, 60%uint63); (43%uint63, 28%uint63); (46%uint63, 26%uint63); (52%uint63, 22%uint63); (57%uint63, 33%uint63); (59%uint63, 27%uint63); (59%uint63, 32%uint63); (41%uint63, 25%uint63); (31%uint63, 60%uint63); (57%uint63, 51%uint63); (46%uint63, 47%uint63); (41%uint63, 38%uint63); (24%uint63, 54%uint63); (29%uint63, 35%uint63); (29%uint63, 36%uint63); (52%uint63, 42%uint63); (41%uint63, 39%uint63); (24%uint63, 62%uint63); (37%uint63, 55%uint63); (48%uint63, 44%uint63); (48%uint63, 45%uint63); (30%uint63, 61%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (14%uint63, 60%uint63); (14%uint63, 60%uint63); (59%uint63, 32%uint63); (49%uint63, 60%uint63); (41%uint63, 20%uint63); (41%uint63, 20%uint63); (53%uint63, 60%uint63); (46%uint63, 47%uint63); (50%uint63, 55%uint63); (52%uint63, 58%uint63); (30%uint63, 61%uint63); (24%uint63, 62%uint63); (29%uint63, 36%uint63); (52%uint63, 42%uint63); (46%uint63, 26%uint63); (34%uint63, 12%uint63); (30%uint63, 61%uint63); (49%uint63, 60%uint63); (59%uint63, 32%uint63); (56%uint63, 55%uint63); (34%uint63, 12%uint63); (59%uint63, 23%uint63); (46%uint63, 26%uint63); (24%uint63, 62%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 3%uint63); (4%uint63, 6%uint63); (10%uint63, 7%uint63); (32%uint63, 8%uint63); (9%uint63, 58%uint63); (26%uint63, 13%uint63); (15%uint63, 11%uint63); (36%uint63, 16%uint63); (33%uint63, 12%uint63); (14%uint63, 58%uint63); (23%uint63, 19%uint63); (45%uint63, 22%uint63); (41%uint63, 21%uint63); (54%uint63, 18%uint63); (17%uint63, 58%uint63); (43%uint63, 24%uint63); (54%uint63, 20%uint63); (62%uint63, 25%uint63); (38%uint63, 28%uint63); (62%uint63, 27%uint63); (39%uint63, 37%uint63); (43%uint63, 35%uint63); (29%uint63, 58%uint63); (48%uint63, 42%uint63); (43%uint63, 46%uint63); (34%uint63, 58%uint63); (43%uint63, 55%uint63); (38%uint63, 53%uint63); (54%uint63, 40%uint63); (36%uint63, 49%uint63); (36%uint63, 50%uint63); (32%uint63, 30%uint63); (32%uint63, 31%uint63); (33%uint63, 59%uint63); (48%uint63, 42%uint63); (47%uint63, 58%uint63); (23%uint63, 57%uint63); (52%uint63, 58%uint63); (44%uint63, 58%uint63); (62%uint63, 27%uint63); (14%uint63, 58%uint63); (23%uint63, 57%uint63); (14%uint63, 58%uint63); (54%uint63, 51%uint63); (56%uint63, 58%uint63); (48%uint63, 42%uint63); (33%uint63, 59%uint63); (63%uint63, 58%uint63); (43%uint63, 24%uint63); (43%uint63, 24%uint63); (62%uint63, 60%uint63); (54%uint63, 40%uint63); (38%uint63, 53%uint63); (32%uint63, 61%uint63); (48%uint63, 42%uint63); (33%uint63, 59%uint63); (38%uint63, 28%uint63); (26%uint63, 13%uint63); (45%uint63, 22%uint63); (43%uint63, 55%uint63); (36%uint63, 50%uint63); (56%uint63, 58%uint63); (54%uint63, 51%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 4%uint63); (22%uint63, 13%uint63); (2%uint63, 3%uint63); (5%uint63, 3%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (6%uint63, 3%uint63); (7%uint63, 3%uint63); (8%uint63, 3%uint63); (9%uint63, 3%uint63); (10%uint63, 3%uint63); (11%uint63, 3%uint63); (12%uint63, 3%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (21%uint63, 31%uint63); (21%uint63, 32%uint63); (21%uint63, 33%uint63); (21%uint63, 34%uint63); (21%uint63, 35%uint63); (21%uint63, 36%uint63); (21%uint63, 37%uint63); (21%uint63, 37%uint63); (38%uint63, 3%uint63); (39%uint63, 3%uint63); (51%uint63, 3%uint63); (52%uint63, 3%uint63); (53%uint63, 3%uint63); (54%uint63, 3%uint63); (55%uint63, 3%uint63); (55%uint63, 3%uint63); (23%uint63, 40%uint63); (23%uint63, 41%uint63); (45%uint63, 3%uint63); (46%uint63, 3%uint63); (27%uint63, 49%uint63); (27%uint63, 50%uint63); (29%uint63, 20%uint63); (25%uint63, 47%uint63); (25%uint63, 48%uint63); (42%uint63, 3%uint63); (43%uint63, 3%uint63); (44%uint63, 3%uint63); (44%uint63, 3%uint63); (23%uint63, 56%uint63); (23%uint63, 57%uint63); (23%uint63, 58%uint63); (23%uint63, 59%uint63); (23%uint63, 59%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (46%uint63, 3%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (21%uint63, 31%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_050_00 : ~halts (TM_from_str "1RB1LA_0LC0LB_1LF0RD_1RE1RB_1RC1RG_1LE1LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RC0RB_1RF0LD_1LE1LB_1LC1LG_1RE1RB_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_01 : ~halts (TM_from_str "1RB1LA_0LC0LE_1LA1RD_1RC0LG_0RE1RF_0RG---_0RB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RC0RE_1RA1LD_1LC0RG_0LE1LF_0LG---_0LB1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_02 : ~halts (TM_from_str "1RB1LA_0LC0RA_0RF1RD_1LE---_1LF0LE_1RG0LB_0LA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0RC0LA_0LF1LD_1RE---_1RF0RE_1LG0RB_0RA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_03 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD0RF_0LA0LD_0RG1LC_---1RE_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD0LF_0RA0RD_0LG1RC_---1LE_1LB1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_04 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE1LC_1RF0LB_---1RG_1LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE1RC_1LF0RB_---1LG_1RD0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_05 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LE0RF_1LF1LC_0RG0LE_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LD_1RD0RA_1RE0LF_1RF1RC_0LG0RE_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_1LE0LD_0RA0LF_1LD0LB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_1RE0RD_0LA0RF_1RD0RB_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_07 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_1LE0LD_0RA0LF_1LD0LB_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_1RE0RD_0LA0RF_1RD0RB_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_08 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_1LE0LF_0RA0LC_1RE0LD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_1RE0RF_0LA0RC_1LE0RD_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_09 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0LA_1LE0RB_1RD1LC_1RG0LD_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0RA_1RE0LB_1LD1RC_1LG0RD_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_10 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RG_1LE---_0RA0LF_1LG0LC_1LB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LG_1RE---_0LA0RF_1RG0RC_1RB1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_11 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD1RF_1RA0LE_0LD0RB_---1RG_0RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1RD_1RD1LF_1LA0RE_0RD0LB_---1LG_0LE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_12 : ~halts (TM_from_str "1RB1LA_0RC1LG_0LD0RB_1LE1RG_---0LF_1RG1LF_1RD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1RG_0RD0LB_1RE1LG_---0RF_1LG1RF_1LD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0LF_1LE0RA_1LA0LC_1LC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RD0RF_1RE0LA_1RA0RC_1RC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0LF_1LE0RA_1RA0LC_1LC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RD0RF_1RE0LA_1LA0RC_1RC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_15 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD0LF_1LE0RA_1RF0LC_1LC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RD0RF_1RE0LA_1LF0RC_1RC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_16 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RF_1RA0LE_1LG0LC_0RD---_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LF_1LA0RE_1RG0RC_0LD---_0RD0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_17 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RG_1LE1LC_0RA0LD_0RE1RF_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD0LG_1RE1RC_0LA0RD_0LE1LF_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_18 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LA1RD_1RC0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RA0LC_1RA1LD_1LC0RE_1LF1RE_0LG1RD_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_19 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RA1RD_1RC0LE_1RF1LE_0RG1LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LA1LD_1LC0RE_1LF1RE_0LG1RD_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_20 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RE0LD_1LB0RG_---0RF_0RA0LG_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0RB_1LE0RD_1RB0LG_---0LF_0LA0RG_1LD0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_21 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1RA_0RG0LE_0LB0RE_0RA0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1LA_0LG0RE_0RB0LE_0LA0LD_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_22 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1RA_0RG0LE_0LB1LC_0RA0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1LA_0LG0RE_0RB1RC_0LA0LD_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1RE0RF_1LF1RB_1RG0LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1LE0LF_1RF1LB_1LG0RE_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LB_---1RF_1RG1RD_0RC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RB_---1LF_1LG1LD_0LC0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_25 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LB_1LC1RF_0RD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RB_1RC1LF_0LD0LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_26 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LB_1RB1RF_0RD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RB_1LB1LF_0LD0LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_27 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1RE0RB_---0RF_1RD0LG_1LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1LE0LB_---0LF_1LD0RG_1RF0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_28 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_0LB1LB_0LF1RF_0RG0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_0RB1RB_0RF1LF_0LG0LA_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_29 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_0LB1LB_0LF1RF_1RG0RA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_0RB1RB_0RF1LF_1LG0LA_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_30 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RG0LD_0LE1LB_1RF0LB_0LA---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LG0RD_0RE1RB_1LF0RB_0RA---_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_050_31 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD0LB_0RA1RE_0RF0LC_0RG1RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD0RB_0LA1LE_0LF0RC_0LG1LA_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_32 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD0LB_1RE0LC_0LE0RF_0RA0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD0RB_1LE0RC_0RE0LF_0LA0LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_33 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RG1LD_1RE0LF_1LA1RD_1RC1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LG1RD_1LE0RF_1RA1LD_1LC1RF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_34 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RG1LD_1RE0LF_1RA1RD_1RC1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LG1RD_1LE0RF_1LA1LD_1LC1RF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_35 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LC_1RA1LB_---1RF_0RG1RD_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RC_1LA1RB_---1LF_0LG1LD_1LB0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_36 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LC_1RE1LB_---0RF_1RG1RA_0LD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RC_1LE1RB_---0LF_1LG1LA_0RD1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_37 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF0LD_0LE1LE_1LB0RC_1RA0RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LE_1LF0RD_0RE1RE_1RB0LC_1LA0LG_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_050_38 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LC_0LE0LB_1RF0RG_0RA0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RC_0RE0RB_1LF0LG_0LA0LE_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_39 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RD1LC_0RF1LE_1RG0LC_---0RD_1LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LD1RC_0LF1RE_1LG0RC_---0LD_1RA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_40 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RA0LA_1LF0RF_1RG0LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RB_0LA0RA_1RF0LF_1LG0RE_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_41 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RB0LA_1LF0RF_1RG0LE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RB_0LB0RA_1RF0LF_1LG0RE_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_42 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LF0LD_0RE0RF_1LB---_1RG0LC_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LF_0RF0RD_0LE0LF_1RB---_1LG0RC_0LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_43 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RG1LD_0LE0RC_0LF0LC_1RG1RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LG1RD_0RE0LC_0RF0RC_1LG1LD_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_44 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1LB_1LA0RE_---1RF_0RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1RB_1RA0LE_---1LF_0LD0LF_1LA0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_45 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1LB_1RA0RE_---1RF_1RD0RF_1RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1RB_1LA0LE_---1LF_1LD0LF_1LB0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_46 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RF_1LE0RC_1LB0LE_0LD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LF_1RE0LC_1RB0RE_0RD0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_47 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD1LB_1RE1LC_1RF0RG_0RB0LA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD1RB_1LE1RC_1LF0LG_0LB0RA_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_48 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD1RE_0LA0LE_0RF0RB_1LC0RG_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD1LE_0RA0RE_0LF0LB_1RC0LG_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_49 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RG_0LA0RF_1RA1LC_0LA1RE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LG_0RA0LF_1LA1RC_0RA1LE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_50 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RA_1LA0RG_0LD1LF_0LB0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LA_1RA0LG_0RD1RF_0RB0RB_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_51 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RA_1LA0RG_0LD1LF_0LB0RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LA_1RA0LG_0RD1RF_0RB0LE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_52 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RA_1LA0RG_0LD1LF_1RE0LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LA_1RA0LG_0RD1RF_1LE0RB_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_53 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RB_1LE0LD_0RA0LC_0LG1RE_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LB_1RE0RD_0LA0RC_0RG1LE_---1RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_54 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0RD_1RF0LE_1LC0LB_---0RG_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0LD_1LF0RE_1RC0RB_---0LG_1RE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_55 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LE_1LE0RG_0LF0RA_1LA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LB_0LD0RE_1RE0LG_0RF0LA_1RA0RC_0LF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_56 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA---_1RF0LE_1LD1LG_1RG1RG_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA---_1LF0RE_1RD1RG_1LG1LG_1LB0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_57 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LE_1RB0LC_1LC0RF_0RG---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RE_1LB0RC_1RC0LF_0LG---_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_58 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0RF_1RG0LE_0LF1RC_0LD0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0LF_1LG0RE_0RF1LC_0RD0LA_1LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_59 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LE0LE_1RA0LF_1LD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1RE0RE_1LA0RF_1RD0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_60 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RD_1LC0LA_0RF1RG_---0RC_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LD_1RC0RA_0LF1LG_---0LC_0LA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_61 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_1LA1LE_0LC1LD_---0RG_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_1RA1RE_0RC1RD_---0LG_1LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_62 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_1RA1LE_0LC1LD_---0RG_1RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_1LA1RE_0RC1RD_---0LG_1LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_63 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1LE1LB_0RG0LA_0RE0LD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LB_1RE1RB_0LG0RA_0LE0RD_---1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_64 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RF_0LE0LD_1LF0LD_0RA0LC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LF_0RE0RD_1RF0RD_0LA0RC_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_65 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LF_1RE0LD_0LC1RA_0RE1LC_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1RF_1LE0RD_0RC1LA_0LE1RC_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_66 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1LB_1RE1LC_0RG1RF_0RB0LA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC1RD_0RD1RB_1LE1RC_0LG1LF_0LB0RA_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_67 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RG_0LE0RD_1LB1RF_1RE0LB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LG_0RE0LD_1RB1LF_1LE0RB_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_68 : ~halts (TM_from_str "1RB1LA_1RC1RB_0RD0LF_1RE0LG_1LF1RD_1LA1LE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC1LB_0LD0RF_1LE0RG_1RF1LD_1RA1RE_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_69 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC1RC_1LA0LE_0RG0RB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0RE_1RC1LC_1RA0RE_0LG0LB_1LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_70 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LE1RC_1LA0LE_0RG0RB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0RE_1RE1LC_1RA0RE_0LG0LB_1LA---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_71 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RA0RD_1RE---_1LF1RC_1LB0LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0RE_0LA0LD_1LE---_1RF1LC_1RB0RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_72 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RA0RD_1RE1RG_1LF0LA_0LB0LE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0LC_1LA0LD_1LE1LG_1RF0RA_0RB0RE_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_73 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LA1LA_1RA1RE_1LG0RF_0RC---_0LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0LD_0RA1RA_1LA1LE_1RG0LF_0LC---_0RB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_74 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LF1LD_1LA0LA_---1RF_1RA1RG_1LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RF1RD_1RA0RA_---1LF_1LA1LG_1RC0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_75 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LD1LC_1LA1RG_---1RF_1LA1LG_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RD1RC_1RA1LG_---1LF_1RA1RG_0RA0LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_76 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LE1LD_1LE0LD_1LA1RA_1RG1RE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RE1RD_1RE0RD_1RA1LA_1LG1LE_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_77 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RG0LD_1LA0LE_1LB0RF_0RA1RC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC1RE_1LG0RD_1RA0RE_1RB0LF_0LA1LC_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_78 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA1RD_0RE---_0RF0LG_1RC0RA_1RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC1LE_1RA1LD_0LE---_0LF0RG_1LC0LA_1LB0RA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_050_79 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA1RD_0RE---_0RF0LG_1RC0RA_1RD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC1LE_1RA1LD_0LE---_0LF0RG_1LC0LA_1LD0RA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_80 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LD1LC_1LE0RA_1LA1RE_1LG0RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0RC1LF_1RD1RC_1RE0LA_1RA1LE_1RG0LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_81 : ~halts (TM_from_str "1RB1LB_0RC---_1RD1RF_1LE0LG_1RC0LD_0RA0RD_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC---_1LD1LF_1RE0RG_1LC0RD_0LA0LD_0LC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_82 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD0LE_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD0RE_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_050_83 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LB0RD_1RC0RF_0LF1LC_0LA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RB0LD_1LC0LF_0RF1RC_0RA1LG_0LA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_84 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0LE_0LE0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0RE_0RE0RG_1LF1RD_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_85 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0LE_1RA0LG_1RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0RE_1LA0RG_1LF1RD_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_86 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RG_1LE0RA_0LA1LF_0LD0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0LG_1RE0LA_0RA1RF_0RD0LD_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_87 : ~halts (TM_from_str "1RB1LB_0RC0RB_1RD0LE_1LE1RG_0LF0LD_0LA0LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LB_1LD0RE_1RE1LG_0RF0RD_0RA0RE_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_88 : ~halts (TM_from_str "1RB1LB_0RC0RB_1RD1RE_1LE1RG_0LF0LD_0LA0LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LB_1LD1LE_1RE1LG_0RF0RD_0RA0RE_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_89 : ~halts (TM_from_str "1RB1LB_0RC0RC_1RD0LE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LC_1LD0RE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_90 : ~halts (TM_from_str "1RB1LB_0RC0RC_1RD1RE_1LE0RG_0LF0LD_0LA0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LC_1LD1LE_1RE0LG_0RF0RD_0RA0RE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_91 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RF_1LE0LB_1RC0LD_0RA0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD1LF_1RE0RB_1LC0RD_0LA0LD_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_92 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RF_1LE0LB_1RC0LD_0RA0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD1LF_1RE0RB_1LC0RD_0LA0LD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_93 : ~halts (TM_from_str "1RB1LB_0RC1LC_0RD0RA_1RE0LF_1LD1RG_0LE0LB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC1RC_0LD0LA_1LE0RF_1RD1LG_0RE0RB_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_94 : ~halts (TM_from_str "1RB1LB_0RC1LG_1LD1LE_0LA0RE_1RF0LG_---0RD_1LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC1RG_1RD1RE_0RA0LE_1LF0RG_---0LD_1RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_95 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RB1RD_0RG0RE_1LF1LE_0LB0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA0LC_1LB1LD_0LG0LE_1RF1RE_0RB0RE_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_96 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RF0LD_1LE---_0LA0LB_1RG0RB_0LA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA0LC_1LF0RD_1RE---_0RA0RB_1LG0LB_0RA1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_050_97 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RF0LD_1LE---_0LA0LB_1RG0RB_0RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA0LC_1LF0RD_1RE---_0RA0RB_1LG0LB_0LD1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_050_98 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LA0RD_---1RE_1RG0RF_1RD0LG_1LF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RA0LD_---1LE_1LG0LF_1LD0RG_1RF1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_050_99 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LF0RD_0RG1RE_1LG1RF_0RE0LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RF0LD_0LG1LE_1RG1LF_0LE0RA_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
