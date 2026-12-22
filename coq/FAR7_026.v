(* FAR7_026.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 26/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 30%uint63); (5%uint63, 32%uint63); (10%uint63, 33%uint63); (11%uint63, 33%uint63); (6%uint63, 7%uint63); (12%uint63, 34%uint63); (13%uint63, 35%uint63); (15%uint63, 36%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (18%uint63, 33%uint63); (19%uint63, 33%uint63); (21%uint63, 41%uint63); (20%uint63, 33%uint63); (23%uint63, 42%uint63); (24%uint63, 43%uint63); (6%uint63, 14%uint63); (6%uint63, 16%uint63); (6%uint63, 17%uint63); (26%uint63, 33%uint63); (29%uint63, 47%uint63); (27%uint63, 33%uint63); (28%uint63, 33%uint63); (29%uint63, 47%uint63); (6%uint63, 22%uint63); (6%uint63, 25%uint63); (6%uint63, 25%uint63); (28%uint63, 33%uint63); (44%uint63, 31%uint63); (57%uint63, 49%uint63); (44%uint63, 40%uint63); (39%uint63, 63%uint63); (44%uint63, 58%uint63); (44%uint63, 60%uint63); (44%uint63, 61%uint63); (50%uint63, 63%uint63); (6%uint63, 48%uint63); (38%uint63, 33%uint63); (57%uint63, 49%uint63); (44%uint63, 61%uint63); (44%uint63, 61%uint63); (44%uint63, 61%uint63); (10%uint63, 37%uint63); (51%uint63, 33%uint63); (6%uint63, 56%uint63); (44%uint63, 61%uint63); (45%uint63, 36%uint63); (57%uint63, 49%uint63); (46%uint63, 33%uint63); (6%uint63, 54%uint63); (50%uint63, 63%uint63); (28%uint63, 33%uint63); (53%uint63, 43%uint63); (62%uint63, 33%uint63); (55%uint63, 36%uint63); (10%uint63, 52%uint63); (57%uint63, 49%uint63); (6%uint63, 56%uint63); (57%uint63, 49%uint63); (57%uint63, 49%uint63); (6%uint63, 54%uint63); (44%uint63, 40%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 42%uint63); (7%uint63, 31%uint63); (5%uint63, 52%uint63); (8%uint63, 33%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 52%uint63); (13%uint63, 52%uint63); (14%uint63, 52%uint63); (15%uint63, 45%uint63); (16%uint63, 46%uint63); (17%uint63, 54%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 22%uint63); (20%uint63, 52%uint63); (21%uint63, 52%uint63); (24%uint63, 54%uint63); (25%uint63, 54%uint63); (23%uint63, 52%uint63); (26%uint63, 54%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 52%uint63); (29%uint63, 52%uint63); (26%uint63, 54%uint63); (34%uint63, 39%uint63); (30%uint63, 52%uint63); (35%uint63, 41%uint63); (32%uint63, 52%uint63); (6%uint63, 38%uint63); (6%uint63, 40%uint63); (47%uint63, 41%uint63); (48%uint63, 41%uint63); (49%uint63, 52%uint63); (36%uint63, 52%uint63); (51%uint63, 52%uint63); (37%uint63, 52%uint63); (3%uint63, 42%uint63); (59%uint63, 62%uint63); (60%uint63, 62%uint63); (43%uint63, 52%uint63); (44%uint63, 52%uint63); (6%uint63, 53%uint63); (6%uint63, 56%uint63); (17%uint63, 54%uint63); (63%uint63, 62%uint63); (17%uint63, 54%uint63); (3%uint63, 42%uint63); (55%uint63, 52%uint63); (50%uint63, 52%uint63); (17%uint63, 54%uint63); (61%uint63, 52%uint63); (48%uint63, 41%uint63); (48%uint63, 41%uint63); (6%uint63, 40%uint63); (6%uint63, 40%uint63); (17%uint63, 54%uint63); (57%uint63, 52%uint63); (6%uint63, 40%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 7%uint63); (3%uint63, 8%uint63); (3%uint63, 9%uint63); (15%uint63, 13%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (17%uint63, 25%uint63); (18%uint63, 26%uint63); (20%uint63, 27%uint63); (22%uint63, 19%uint63); (24%uint63, 29%uint63); (3%uint63, 16%uint63); (4%uint63, 14%uint63); (3%uint63, 31%uint63); (3%uint63, 32%uint63); (33%uint63, 28%uint63); (3%uint63, 34%uint63); (38%uint63, 37%uint63); (3%uint63, 23%uint63); (4%uint63, 21%uint63); (3%uint63, 39%uint63); (43%uint63, 40%uint63); (44%uint63, 41%uint63); (46%uint63, 42%uint63); (45%uint63, 36%uint63); (55%uint63, 52%uint63); (61%uint63, 58%uint63); (4%uint63, 12%uint63); (4%uint63, 12%uint63); (3%uint63, 35%uint63); (4%uint63, 12%uint63); (4%uint63, 30%uint63); (45%uint63, 47%uint63); (55%uint63, 52%uint63); (3%uint63, 60%uint63); (4%uint63, 12%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (3%uint63, 48%uint63); (3%uint63, 49%uint63); (3%uint63, 56%uint63); (3%uint63, 51%uint63); (45%uint63, 47%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (61%uint63, 58%uint63); (4%uint63, 57%uint63); (22%uint63, 63%uint63); (24%uint63, 29%uint63); (24%uint63, 29%uint63); (3%uint63, 59%uint63); (4%uint63, 50%uint63); (24%uint63, 29%uint63); (55%uint63, 52%uint63); (4%uint63, 62%uint63); (4%uint63, 12%uint63); (3%uint63, 60%uint63); (24%uint63, 29%uint63); (33%uint63, 28%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 22%uint63); (2%uint63, 3%uint63); (6%uint63, 25%uint63); (2%uint63, 5%uint63); (8%uint63, 26%uint63); (2%uint63, 7%uint63); (10%uint63, 30%uint63); (2%uint63, 9%uint63); (12%uint63, 31%uint63); (2%uint63, 11%uint63); (14%uint63, 38%uint63); (2%uint63, 13%uint63); (16%uint63, 42%uint63); (2%uint63, 15%uint63); (18%uint63, 43%uint63); (2%uint63, 17%uint63); (20%uint63, 47%uint63); (2%uint63, 19%uint63); (20%uint63, 47%uint63); (2%uint63, 19%uint63); (2%uint63, 28%uint63); (21%uint63, 22%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (23%uint63, 22%uint63); (24%uint63, 22%uint63); (2%uint63, 35%uint63); (39%uint63, 26%uint63); (2%uint63, 40%uint63); (27%uint63, 22%uint63); (29%uint63, 22%uint63); (49%uint63, 26%uint63); (50%uint63, 26%uint63); (2%uint63, 46%uint63); (57%uint63, 26%uint63); (51%uint63, 31%uint63); (2%uint63, 52%uint63); (34%uint63, 22%uint63); (2%uint63, 36%uint63); (59%uint63, 26%uint63); (2%uint63, 52%uint63); (37%uint63, 22%uint63); (41%uint63, 22%uint63); (54%uint63, 31%uint63); (55%uint63, 31%uint63); (59%uint63, 26%uint63); (41%uint63, 22%uint63); (20%uint63, 47%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 61%uint63); (59%uint63, 26%uint63); (60%uint63, 31%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (60%uint63, 31%uint63); (2%uint63, 53%uint63); (2%uint63, 48%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (58%uint63, 42%uint63); (2%uint63, 48%uint63); (62%uint63, 42%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 6%uint63); (7%uint63, 19%uint63); (8%uint63, 20%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (15%uint63, 21%uint63); (4%uint63, 9%uint63); (4%uint63, 10%uint63); (28%uint63, 56%uint63); (29%uint63, 57%uint63); (30%uint63, 37%uint63); (34%uint63, 38%uint63); (35%uint63, 39%uint63); (36%uint63, 40%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (4%uint63, 14%uint63); (15%uint63, 22%uint63); (15%uint63, 23%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 49%uint63); (4%uint63, 51%uint63); (4%uint63, 24%uint63); (58%uint63, 40%uint63); (60%uint63, 40%uint63); (60%uint63, 40%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (59%uint63, 57%uint63); (4%uint63, 54%uint63); (61%uint63, 57%uint63); (63%uint63, 57%uint63); (4%uint63, 55%uint63); (36%uint63, 40%uint63); (36%uint63, 40%uint63); (15%uint63, 62%uint63); (15%uint63, 62%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (4%uint63, 27%uint63); (4%uint63, 51%uint63); (50%uint63, 21%uint63); (4%uint63, 51%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (16%uint63, 6%uint63); (18%uint63, 7%uint63); (2%uint63, 36%uint63); (20%uint63, 8%uint63); (21%uint63, 9%uint63); (4%uint63, 39%uint63); (5%uint63, 40%uint63); (10%uint63, 42%uint63); (11%uint63, 43%uint63); (56%uint63, 22%uint63); (56%uint63, 31%uint63); (56%uint63, 33%uint63); (56%uint63, 34%uint63); (56%uint63, 35%uint63); (56%uint63, 35%uint63); (16%uint63, 6%uint63); (48%uint63, 19%uint63); (16%uint63, 6%uint63); (41%uint63, 63%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (12%uint63, 43%uint63); (53%uint63, 63%uint63); (54%uint63, 63%uint63); (55%uint63, 63%uint63); (55%uint63, 63%uint63); (57%uint63, 23%uint63); (58%uint63, 24%uint63); (59%uint63, 25%uint63); (60%uint63, 26%uint63); (13%uint63, 43%uint63); (60%uint63, 26%uint63); (14%uint63, 43%uint63); (15%uint63, 43%uint63); (15%uint63, 43%uint63); (37%uint63, 36%uint63); (18%uint63, 38%uint63); (17%uint63, 40%uint63); (44%uint63, 36%uint63); (45%uint63, 36%uint63); (56%uint63, 31%uint63); (46%uint63, 36%uint63); (47%uint63, 36%uint63); (18%uint63, 49%uint63); (18%uint63, 50%uint63); (18%uint63, 51%uint63); (18%uint63, 52%uint63); (16%uint63, 6%uint63); (27%uint63, 40%uint63); (28%uint63, 40%uint63); (29%uint63, 40%uint63); (30%uint63, 40%uint63); (56%uint63, 31%uint63); (56%uint63, 31%uint63); (56%uint63, 31%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (16%uint63, 6%uint63); (32%uint63, 40%uint63); (32%uint63, 40%uint63); (47%uint63, 36%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (19%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 50%uint63); (41%uint63, 21%uint63); (2%uint63, 54%uint63); (60%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (42%uint63, 21%uint63); (62%uint63, 21%uint63); (43%uint63, 21%uint63); (62%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 38%uint63); (49%uint63, 21%uint63); (2%uint63, 38%uint63); (51%uint63, 21%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (40%uint63, 23%uint63); (42%uint63, 24%uint63); (44%uint63, 25%uint63); (46%uint63, 26%uint63); (47%uint63, 27%uint63); (48%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (2%uint63, 31%uint63); (57%uint63, 21%uint63); (2%uint63, 33%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (19%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 53%uint63); (2%uint63, 61%uint63); (2%uint63, 54%uint63); (2%uint63, 62%uint63); (2%uint63, 55%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (30%uint63, 21%uint63); (32%uint63, 21%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (49%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (23%uint63, 3%uint63); (14%uint63, 7%uint63); (8%uint63, 13%uint63); (34%uint63, 6%uint63); (20%uint63, 11%uint63); (10%uint63, 44%uint63); (42%uint63, 9%uint63); (25%uint63, 29%uint63); (52%uint63, 12%uint63); (15%uint63, 63%uint63); (41%uint63, 29%uint63); (32%uint63, 27%uint63); (34%uint63, 17%uint63); (55%uint63, 19%uint63); (14%uint63, 18%uint63); (20%uint63, 22%uint63); (31%uint63, 44%uint63); (50%uint63, 29%uint63); (34%uint63, 24%uint63); (14%uint63, 26%uint63); (30%uint63, 63%uint63); (23%uint63, 16%uint63); (20%uint63, 37%uint63); (34%uint63, 39%uint63); (47%uint63, 44%uint63); (40%uint63, 59%uint63); (14%uint63, 38%uint63); (49%uint63, 63%uint63); (55%uint63, 36%uint63); (52%uint63, 51%uint63); (42%uint63, 33%uint63); (25%uint63, 45%uint63); (23%uint63, 21%uint63); (14%uint63, 54%uint63); (50%uint63, 29%uint63); (46%uint63, 63%uint63); (60%uint63, 44%uint63); (20%uint63, 37%uint63); (42%uint63, 43%uint63); (34%uint63, 39%uint63); (23%uint63, 28%uint63); (25%uint63, 62%uint63); (32%uint63, 56%uint63); (57%uint63, 63%uint63); (55%uint63, 61%uint63); (52%uint63, 58%uint63); (14%uint63, 54%uint63); (55%uint63, 53%uint63); (34%uint63, 39%uint63); (41%uint63, 29%uint63); (23%uint63, 35%uint63); (50%uint63, 29%uint63); (60%uint63, 44%uint63); (23%uint63, 48%uint63); (40%uint63, 59%uint63); (55%uint63, 53%uint63); (41%uint63, 29%uint63); (40%uint63, 59%uint63); (52%uint63, 58%uint63); (50%uint63, 29%uint63); (57%uint63, 63%uint63); (32%uint63, 56%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 2%uint63); (9%uint63, 3%uint63); (25%uint63, 4%uint63); (26%uint63, 6%uint63); (15%uint63, 7%uint63); (28%uint63, 11%uint63); (8%uint63, 10%uint63); (16%uint63, 61%uint63); (17%uint63, 63%uint63); (9%uint63, 27%uint63); (29%uint63, 45%uint63); (9%uint63, 31%uint63); (9%uint63, 32%uint63); (9%uint63, 33%uint63); (15%uint63, 18%uint63); (15%uint63, 19%uint63); (15%uint63, 20%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (8%uint63, 14%uint63); (9%uint63, 52%uint63); (9%uint63, 53%uint63); (9%uint63, 54%uint63); (9%uint63, 54%uint63); (34%uint63, 63%uint63); (35%uint63, 63%uint63); (25%uint63, 30%uint63); (36%uint63, 63%uint63); (37%uint63, 63%uint63); (26%uint63, 55%uint63); (25%uint63, 38%uint63); (25%uint63, 39%uint63); (25%uint63, 40%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (26%uint63, 57%uint63); (26%uint63, 59%uint63); (26%uint63, 60%uint63); (8%uint63, 21%uint63); (8%uint63, 22%uint63); (8%uint63, 23%uint63); (8%uint63, 24%uint63); (29%uint63, 62%uint63); (47%uint63, 63%uint63); (15%uint63, 51%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (15%uint63, 51%uint63); (8%uint63, 24%uint63); (25%uint63, 56%uint63); (25%uint63, 58%uint63); (25%uint63, 58%uint63); (28%uint63, 11%uint63); (26%uint63, 60%uint63); (28%uint63, 11%uint63); (26%uint63, 60%uint63); (28%uint63, 11%uint63); (28%uint63, 11%uint63); (8%uint63, 10%uint63); (29%uint63, 62%uint63); (8%uint63, 10%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_026_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0RA_1RE1LA_0LD---_1LG0RA_0LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0LA_1LE1RA_0RD---_1RG0LA_0RA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0RA_1RE1LA_1LD---_1LG0RA_0LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0LA_1LE1RA_1RD---_1RG0LA_0RA1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_0LD1RE_1RC---_0LC0LG_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_0RD1LE_1LC---_0RC0RG_0RA1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1RG_1LD1LA_0RF0RB_0LA1RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD1LG_1RD1RA_0LF0LB_0RA1LB_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_04 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RA_0LE1RB_1RA0LC_1LC0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LA_0RE1LB_1LA0RC_1RC0LG_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_05 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RA_0LE1RB_1RA0LC_1LC0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LA_0RE1LB_1LA0RC_1RC0LG_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_06 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RE_1LE0RG_0LA1LB_0RG0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD1LE_1RE0LG_0RA1RB_0LG0RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_07 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0RA_1RE0LA_1LA1LD_0LE0LD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD0LA_1LE0RA_1RA1RD_0RE0RD_1RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_08 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RB_1RD1RE_1LA0LE_1RF1LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LB_1LD1LE_1RA0RE_1LF1RC_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0RC_1RE0RB_1LA0LA_0LA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0LC_1LE0LB_1RA0RA_0RA0RD_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0RC_1RE0RB_1LA0LA_1RG0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0LC_1LE0LB_1RA0RA_1LG0RD_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_11 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE0LD_0LC1RG_1RF---_1RG0RA_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RB0LC_0LE0RD_0RC1LG_1LF---_1LG0LA_1RD0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_12 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RD0LB_0LA0RE_1RA0RF_1LD1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LD0RB_0RA0LE_1LA0LF_1RD1LG_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_13 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RF1RD_1RE1LB_0RC0RA_1LG0RE_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LF1LD_1LE1RB_0LC0LA_1RG0LE_---1RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE0LD_1LE0RF_1LA0LB_0RE0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE0RD_1RE0LF_1RA0RB_0LE0LG_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE0RD_---1RE_1LF1LA_1RC1LG_1LF0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE0LD_---1LE_1RF1RA_1LC1RG_1RF0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_0RE0LB_1RA1LE_0LG1RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_0LE0RB_1LA1RE_0RG1LD_---1RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LG1LD_1RE0RF_---1LF_1LA0RG_1RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RG1RD_1LE0LF_---1RF_1RA0LG_1LD0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LG0LD_1RE0RG_0RA0RC_0LB---_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RG0RD_1LE0LG_0LA0LC_0RB---_1LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LG0LD_1RE0RG_0RA1RD_0LB---_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RG0RD_1LE0LG_0LA1LD_0RB---_1LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LA_1LC1RE_1RF---_1RB0LG_0LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RA_1RC1LE_1LF---_1LB0RG_0RD0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_21 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LE0RD_---0RB_1LF1RE_1LG1LA_0RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LC_1RE0LD_---0LB_1RF1LE_1RG1RA_0LE0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_22 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_0LB1LB_0LF1RF_0RG0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_0RB1RB_0RF1LF_0LG0LA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_23 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_0LB1LB_1LA1RF_0RG0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_0RB1RB_1RA1LF_0LG0LA_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_24 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RG0RD_1RA1RE_0LA1LG_0LB---_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LG0LD_1LA1LE_0RA1RG_0RB---_1RA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_25 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RG1LD_0LE1LD_1LF1LB_1LA0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LG1RD_0RE1RD_1RF1RB_1RA0LB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_26 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_---0RE_1LB0RF_1LE0RG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_---0LE_1RB0LF_1RE0LG_0LA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_27 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_---1RE_1RF1RG_0LA1LB_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_---1LE_1LF1LG_0RA1RB_0LA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_026_28 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RE1LA_1RA0RF_0LC0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1LE1RA_1LA0LF_0RC0LG_1LB---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_29 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE0LB_0RB0RF_0LC1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE0RB_0LB0LF_0RC1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_30 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LC_0RE1RA_---0RD_1LA1LG_1LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RC_0LE1LA_---0LD_1RA1RG_1RA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_31 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_---0RE_0RC0LF_0RG1LC_1LF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_---0LE_0LC0RF_0LG1RC_1RF1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_32 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_---0RE_0RC1LF_0RG1LC_1LF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_---0LE_0LC1RF_0LG1RC_1RF1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_33 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_---0RE_0RC1RG_0RG1LC_1LF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_---0LE_0LC1LG_0LG1RC_1RF1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_34 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_---0RE_1LF1RE_0RG1LC_1RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_---0LE_1RF1LE_0LG1RC_1LE0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_35 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1LA_---1RE_1RF1RG_0LA1LB_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LC1RA_---1LE_1LF1LG_0RA1RB_0LA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_36 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LB_1LA1RE_0RC---_1LA0RG_1RF1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RB_1RA1LE_0LC---_1RA0LG_1LF1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_37 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LB_1LE0LB_1RA1RG_1LD1LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD1RB_1RE0RB_1LA1LG_1RD1RA_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_38 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE1LD_0RB1LA_0RG1RA_0LA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE1RD_0LB1RA_0LG1LA_0RA0RD_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_39 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LB_0RE1LB_1RA0RA_0LG1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RB_0LE1RB_1LA0LA_0RG1LE_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_40 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LB_0RE1LB_1RA0RG_0LC1RE_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RB_0LE1RB_1LA0LG_0RC1LE_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_41 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA1RD_---1RE_1RC0RA_0LG0RA_0RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA1LD_---1LE_1LC0LA_0RG0LA_0LB0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_42 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LC_0RE1LB_1RC1RD_---1RG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RC_0LE1RB_1LC1LD_---1LG_1LD1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_43 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_0RE1LB_1RA0RA_---1RE_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_0LE1RB_1LA0LA_---1LE_0RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_44 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1RD0RE_0RA0LE_1LG---_0LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1LD0LE_0LA0RE_1RG---_0RC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_45 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1RD0RE_0RA1RB_1LG---_0LC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1LD0LE_0LA1LB_1RG---_0RC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_46 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0RC_1RE0RF_1LA0RA_1LE1RC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0LC_1LE0LF_1RA0LA_1RE1LC_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_47 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_---1LE_1LA0LB_1LE1LA_0LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1LD_---1RE_1RA0RB_1RE1RA_0RC0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_48 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_---1LE_1LA0LB_1LE1LA_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1LD_---1RE_1RA0RB_1RE1RA_1LB0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_49 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1RD_---1RE_0RC0RA_1LA0LE_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF1LD_---1LE_0LC0LA_1RA0RE_0LB1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_026_50 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LC0LB_0RA1LC_0RD---_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE1RD_0RC0RB_0LA1RC_0LD---_0LA1LF") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_51 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LC0LE_0RA0RC_1RC---_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE1RD_0RC0RE_0LA0LC_1LC---_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_52 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RG0RD_1RC1LE_0RA---_0LC0LB_1LF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LG0LD_1LC1RE_0LA---_0RC0RB_1RF1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_53 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RB0LD_1RE1LA_1RF---_0RG0RE_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RC_1LB0RD_1LE1RA_1LF---_0LG0LE_1LC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_54 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RG0LD_1RE1LA_1RF---_0RC0RE_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RC_1LG0RD_1LE1RA_1LF---_0LC0LE_1LB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_55 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RG0LD_1RE1LA_1RF---_0RC0RE_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RC_1LG0RD_1LE1RA_1LF---_0LC0LE_1LB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_56 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RE0LD_1RE1LB_0RA0RG_1LD0RG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LE0RD_1LE1RB_0LA0LG_1RD0LG_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_57 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0LD_1RE1LB_0RA0RG_1LD0RG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LF0RD_1LE1RB_0LA0LG_1RD0LG_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_58 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0LD_1RE1LB_0RA1RB_1LD0RG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LF0RD_1LE1RB_0LA1LB_1RD0LG_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_59 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RB0LD_1RE1LA_1RF---_0RG0RE_1RC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RG_1LB0RD_1LE1RA_1LF---_0LG0LE_1LC0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_60 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RG0LD_1RE1LA_1RF---_0RC0RE_1RB0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1RG_1LG0RD_1LE1RA_1LF---_0LC0LE_1LB0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_61 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0LD_1LE1LD_0RB0RG_1RG1LF_0RE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LA_---0RD_1RE1RD_0LB0LG_1LG1RF_0LE1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_62 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0LD_1RE1RB_0RB0RG_1RG1LF_0RE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LA_---0RD_1LE1LB_0LB0LG_1LG1RF_0LE1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_026_63 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0RE1LG_0LF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_026_64 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0RG1RF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LB0LD_1LC1RE_0RD0RC_0LG1LF_0RE---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_65 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RA1RD_---0RE_1LF0RC_1LB1LG_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LA_1LA1LD_---0LE_1RF0LC_1RB1RG_0RA1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_66 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RG0RD_1RE1RE_1LA0RA_0LE1LE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_0LG0LD_1LE1LE_1RA0LA_0RE1RE_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_67 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA0LD_0RC0RE_1RD---_0LG0RF_0LB1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA0RD_0LC0LE_1LD---_0RG0LF_0RB1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_68 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_0LA1RE_1LA0RA_0LE1LE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_0RA1LE_1RA0LA_0RE1RE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_69 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_0LA1RE_1LA0RA_0LE1LE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_0RA1LE_1RA0LA_0RE1RE_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_70 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_0LA1RE_1LA0RA_0LE1LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_0RA1LE_1RA0LA_0RE1RE_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_71 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_1RE1RE_1LA0RA_0LE1LE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_1LE1LE_1RA0LA_0RE1RE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_72 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_1RE1RE_1LA0RA_0LE1LE_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_1LE1LE_1RA0LA_0RE1RE_1RD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_73 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0RD_1RE1RE_1LA0RA_0LE1LE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0LD_1LE1LE_1RA0LA_0RE1RE_1LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_74 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LA0LD_1RE0RB_0RC---_0LD0RG_1RG1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RA0RD_1LE0LB_0LC---_0RD0LG_1LG1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_75 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LA1LA_---0RE_1LC0RG_0LA1LE_0RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RA1RA_---0LE_1RC0LG_0RA1RE_0LF0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_76 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_0LE0RE_1RA1RF_0LA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RD0RC_0RE0LE_1LA1LF_0RA0LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_77 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0RE_0RC1LF_1LD0RG_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA0LE_0LC1RF_1RD0LG_1LF0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_78 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_0LE1LF_1RA1RA_1RG0LD_0RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_0RE1RF_1LA1LA_1LG0RD_0LC0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_79 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA0RG_0RA1RD_0LD0LB_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RA0LG_0LA1LD_0RD0RB_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_80 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE1RD_0RG0RB_1RF0RF_1LA1LD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE1LD_0LG0LB_1LF0LF_1RA1RD_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_81 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RF0LD_1LA0LD_0RA---_1LC1RG_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LF0RD_1RA0RD_0LA---_1RC1LG_0RG0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_82 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_0LE0RD_1RC0LG_1LD---_1RB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LF_0LA0RD_0RE0LD_1LC0RG_1RD---_1LB0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_83 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_0LE0RD_1RC1LG_1LD---_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LF_0LA0RD_0RE0LD_1LC1RG_1RD---_0RD0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_84 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RC1RD_1RE0LD_1LA0RA_1LC0RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LC1LD_1LE0RD_1RA0LA_1RC0LA_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_85 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1LD0RE_0LA0LE_1LE1LG_1RC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LA_1RD0LE_0RA0RE_1RE1RG_1LC0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_86 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RC_1RE0LG_1LA0RB_1LG0RC_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LC_1LE0RG_1RA0LB_1RG0LC_0RA0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_87 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1LE0RC_1RA0LD_1RG0LA_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1RE0LC_1LA0RD_1LG0RA_1LF0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_88 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1RE0LA_1RF1RA_1LG0RC_1LD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1LE0RA_1LF1LA_1RG0LC_1RD0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_89 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RA_0RE0LA_1LF1LB_1LD0LG_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LA_0LE0RA_1RF1RB_1RD0RG_0RC0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_90 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RA_0RE0LA_1LF1LB_1LD0LG_0LC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LA_0LE0RA_1RF1RB_1RD0RG_0RC1LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_026_91 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_1RE0RA_1LA0RG_0LG1RE_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RC_1LE0LA_1RA0LG_0RG1LE_0RA0LC") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_92 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RA_1LE0RA_0LF1LE_0LG1RF_1LC0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LA_1RE0LA_0RF1RE_0RG1LF_1RC0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_93 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0LE_1RA0LC_1LA0LB_1RF0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0RE_1LA0RC_1RA0RB_1LF0LG_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_026_94 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1LE0RA_0LF0LD_1LB0LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LG_1RE0LA_0RF0RD_1RB0RD_0LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_95 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RA_0LE---_1LE1LF_0LG1LB_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD0LA_0RE---_1RE1RF_0RG1RB_1LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_026_96 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RA_0LE---_1LF1LB_0LG1LE_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD0LA_0RE---_1RF1RB_0RG1RE_1LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_97 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LC1LD_0LF0LE_0RA0RG_1RG1LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RC_1RC1RD_0RF0RE_0LA0LG_1LG1RD_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_98 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_0LE1RG_1LC1LF_1LE1LB_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD0LA_0RE1LG_1RC1RF_1RE1RB_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_026_99 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0RG_1LE0LA_0LF0RF_1RA1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0LG_1RE0RA_0RF0LF_1LA1RB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
