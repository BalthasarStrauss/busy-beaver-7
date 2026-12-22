(* FAR7_054.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 54/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (7%uint63, 19%uint63); (8%uint63, 21%uint63); (18%uint63, 15%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (24%uint63, 34%uint63); (25%uint63, 36%uint63); (26%uint63, 37%uint63); (28%uint63, 39%uint63); (27%uint63, 21%uint63); (29%uint63, 21%uint63); (20%uint63, 15%uint63); (22%uint63, 15%uint63); (23%uint63, 15%uint63); (2%uint63, 9%uint63); (18%uint63, 16%uint63); (2%uint63, 10%uint63); (18%uint63, 17%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 51%uint63); (2%uint63, 33%uint63); (2%uint63, 52%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (18%uint63, 40%uint63); (54%uint63, 39%uint63); (18%uint63, 42%uint63); (18%uint63, 43%uint63); (55%uint63, 39%uint63); (18%uint63, 44%uint63); (47%uint63, 15%uint63); (55%uint63, 39%uint63); (48%uint63, 15%uint63); (49%uint63, 15%uint63); (50%uint63, 15%uint63); (28%uint63, 39%uint63); (28%uint63, 39%uint63); (2%uint63, 35%uint63); (2%uint63, 38%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (59%uint63, 15%uint63); (2%uint63, 33%uint63); (2%uint63, 33%uint63); (62%uint63, 15%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 45%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 46%uint63); (2%uint63, 52%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 11%uint63); (35%uint63, 13%uint63); (21%uint63, 30%uint63); (37%uint63, 14%uint63); (41%uint63, 15%uint63); (42%uint63, 16%uint63); (43%uint63, 17%uint63); (44%uint63, 18%uint63); (45%uint63, 19%uint63); (46%uint63, 20%uint63); (22%uint63, 31%uint63); (46%uint63, 20%uint63); (23%uint63, 32%uint63); (24%uint63, 33%uint63); (25%uint63, 34%uint63); (26%uint63, 36%uint63); (27%uint63, 38%uint63); (28%uint63, 39%uint63); (29%uint63, 40%uint63); (29%uint63, 40%uint63); (4%uint63, 50%uint63); (5%uint63, 50%uint63); (6%uint63, 50%uint63); (7%uint63, 50%uint63); (8%uint63, 50%uint63); (9%uint63, 50%uint63); (10%uint63, 50%uint63); (12%uint63, 50%uint63); (12%uint63, 50%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (35%uint63, 13%uint63); (48%uint63, 47%uint63); (35%uint63, 13%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (48%uint63, 47%uint63); (35%uint63, 13%uint63); (35%uint63, 13%uint63); (35%uint63, 13%uint63); (35%uint63, 13%uint63); (35%uint63, 13%uint63); (35%uint63, 13%uint63); (48%uint63, 60%uint63); (49%uint63, 51%uint63); (37%uint63, 58%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (24%uint63, 33%uint63); (24%uint63, 33%uint63); (48%uint63, 60%uint63); (27%uint63, 38%uint63); (27%uint63, 38%uint63); (48%uint63, 47%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 45%uint63); (51%uint63, 21%uint63); (16%uint63, 46%uint63); (17%uint63, 47%uint63); (18%uint63, 48%uint63); (19%uint63, 49%uint63); (20%uint63, 50%uint63); (20%uint63, 50%uint63); (54%uint63, 24%uint63); (54%uint63, 27%uint63); (54%uint63, 28%uint63); (54%uint63, 35%uint63); (54%uint63, 38%uint63); (54%uint63, 40%uint63); (54%uint63, 41%uint63); (54%uint63, 42%uint63); (54%uint63, 42%uint63); (56%uint63, 22%uint63); (13%uint63, 23%uint63); (55%uint63, 6%uint63); (56%uint63, 25%uint63); (13%uint63, 26%uint63); (55%uint63, 7%uint63); (56%uint63, 29%uint63); (56%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (55%uint63, 8%uint63); (55%uint63, 9%uint63); (55%uint63, 10%uint63); (13%uint63, 33%uint63); (56%uint63, 34%uint63); (55%uint63, 11%uint63); (55%uint63, 11%uint63); (56%uint63, 39%uint63); (13%uint63, 36%uint63); (56%uint63, 43%uint63); (56%uint63, 44%uint63); (56%uint63, 44%uint63); (13%uint63, 37%uint63); (13%uint63, 37%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (15%uint63, 45%uint63); (52%uint63, 53%uint63); (62%uint63, 61%uint63); (56%uint63, 59%uint63); (58%uint63, 53%uint63); (54%uint63, 57%uint63); (63%uint63, 24%uint63); (56%uint63, 30%uint63); (62%uint63, 61%uint63); (13%uint63, 60%uint63); (55%uint63, 6%uint63); (56%uint63, 59%uint63); (62%uint63, 61%uint63); (58%uint63, 53%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (41%uint63, 25%uint63); (42%uint63, 26%uint63); (43%uint63, 27%uint63); (45%uint63, 28%uint63); (47%uint63, 29%uint63); (47%uint63, 29%uint63); (54%uint63, 21%uint63); (2%uint63, 30%uint63); (55%uint63, 21%uint63); (2%uint63, 32%uint63); (55%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 53%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (19%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (35%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (4%uint63, 21%uint63); (5%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (58%uint63, 22%uint63); (59%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 35%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (19%uint63, 21%uint63); (46%uint63, 21%uint63); (45%uint63, 21%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (52%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 34%uint63); (2%uint63, 54%uint63); (2%uint63, 34%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 36%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (39%uint63, 22%uint63); (44%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (53%uint63, 26%uint63); (54%uint63, 27%uint63); (56%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 55%uint63); (33%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 55%uint63); (43%uint63, 21%uint63); (34%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 59%uint63); (46%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 36%uint63); (2%uint63, 60%uint63); (2%uint63, 41%uint63); (2%uint63, 41%uint63); (2%uint63, 35%uint63); (2%uint63, 61%uint63); (2%uint63, 37%uint63); (2%uint63, 62%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (42%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (37%uint63, 26%uint63); (42%uint63, 27%uint63); (49%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (2%uint63, 52%uint63); (2%uint63, 57%uint63); (2%uint63, 35%uint63); (2%uint63, 58%uint63); (2%uint63, 60%uint63); (56%uint63, 21%uint63); (2%uint63, 40%uint63); (2%uint63, 63%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (59%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 63%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (19%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 45%uint63); (62%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (62%uint63, 21%uint63); (32%uint63, 21%uint63); (38%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 53%uint63); (36%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 54%uint63); (41%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (40%uint63, 22%uint63); (42%uint63, 23%uint63); (43%uint63, 24%uint63); (44%uint63, 25%uint63); (45%uint63, 26%uint63); (47%uint63, 27%uint63); (49%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 35%uint63); (55%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 41%uint63); (19%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 57%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (33%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (33%uint63, 2%uint63); (34%uint63, 3%uint63); (35%uint63, 4%uint63); (41%uint63, 5%uint63); (41%uint63, 6%uint63); (41%uint63, 7%uint63); (41%uint63, 8%uint63); (41%uint63, 9%uint63); (41%uint63, 10%uint63); (41%uint63, 10%uint63); (33%uint63, 15%uint63); (33%uint63, 16%uint63); (33%uint63, 17%uint63); (33%uint63, 18%uint63); (34%uint63, 36%uint63); (34%uint63, 37%uint63); (34%uint63, 39%uint63); (34%uint63, 40%uint63); (33%uint63, 24%uint63); (33%uint63, 25%uint63); (33%uint63, 26%uint63); (33%uint63, 27%uint63); (33%uint63, 27%uint63); (34%uint63, 42%uint63); (34%uint63, 48%uint63); (34%uint63, 49%uint63); (34%uint63, 49%uint63); (43%uint63, 56%uint63); (44%uint63, 57%uint63); (45%uint63, 58%uint63); (46%uint63, 59%uint63); (32%uint63, 11%uint63); (32%uint63, 12%uint63); (32%uint63, 13%uint63); (32%uint63, 14%uint63); (35%uint63, 28%uint63); (35%uint63, 29%uint63); (47%uint63, 59%uint63); (35%uint63, 30%uint63); (35%uint63, 31%uint63); (32%uint63, 19%uint63); (35%uint63, 38%uint63); (32%uint63, 20%uint63); (32%uint63, 21%uint63); (32%uint63, 22%uint63); (32%uint63, 23%uint63); (32%uint63, 23%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63); (41%uint63, 60%uint63); (41%uint63, 60%uint63); (41%uint63, 50%uint63); (41%uint63, 51%uint63); (41%uint63, 51%uint63); (47%uint63, 59%uint63); (41%uint63, 61%uint63); (41%uint63, 62%uint63); (41%uint63, 63%uint63); (41%uint63, 63%uint63); (41%uint63, 10%uint63); (41%uint63, 52%uint63); (41%uint63, 53%uint63); (41%uint63, 54%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (20%uint63, 2%uint63); (21%uint63, 3%uint63); (22%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 6%uint63); (36%uint63, 7%uint63); (36%uint63, 8%uint63); (36%uint63, 9%uint63); (36%uint63, 10%uint63); (36%uint63, 10%uint63); (21%uint63, 38%uint63); (21%uint63, 39%uint63); (21%uint63, 40%uint63); (21%uint63, 41%uint63); (20%uint63, 11%uint63); (20%uint63, 12%uint63); (20%uint63, 13%uint63); (20%uint63, 14%uint63); (19%uint63, 15%uint63); (19%uint63, 16%uint63); (19%uint63, 17%uint63); (19%uint63, 18%uint63); (21%uint63, 47%uint63); (21%uint63, 48%uint63); (21%uint63, 49%uint63); (21%uint63, 49%uint63); (20%uint63, 23%uint63); (42%uint63, 55%uint63); (43%uint63, 56%uint63); (44%uint63, 57%uint63); (45%uint63, 58%uint63); (20%uint63, 24%uint63); (20%uint63, 25%uint63); (20%uint63, 26%uint63); (20%uint63, 26%uint63); (19%uint63, 27%uint63); (46%uint63, 58%uint63); (22%uint63, 28%uint63); (22%uint63, 29%uint63); (22%uint63, 30%uint63); (22%uint63, 31%uint63); (19%uint63, 32%uint63); (19%uint63, 33%uint63); (19%uint63, 34%uint63); (19%uint63, 35%uint63); (19%uint63, 35%uint63); (22%uint63, 37%uint63); (22%uint63, 59%uint63); (22%uint63, 59%uint63); (36%uint63, 9%uint63); (36%uint63, 9%uint63); (36%uint63, 50%uint63); (36%uint63, 51%uint63); (36%uint63, 51%uint63); (36%uint63, 60%uint63); (36%uint63, 61%uint63); (36%uint63, 62%uint63); (36%uint63, 63%uint63); (46%uint63, 58%uint63); (36%uint63, 52%uint63); (36%uint63, 53%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (17%uint63, 6%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (20%uint63, 9%uint63); (22%uint63, 10%uint63); (22%uint63, 10%uint63); (11%uint63, 16%uint63); (11%uint63, 21%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (12%uint63, 39%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (12%uint63, 45%uint63); (11%uint63, 29%uint63); (12%uint63, 47%uint63); (12%uint63, 50%uint63); (12%uint63, 52%uint63); (12%uint63, 54%uint63); (12%uint63, 56%uint63); (12%uint63, 58%uint63); (12%uint63, 58%uint63); (17%uint63, 41%uint63); (17%uint63, 48%uint63); (20%uint63, 61%uint63); (17%uint63, 53%uint63); (17%uint63, 55%uint63); (20%uint63, 61%uint63); (17%uint63, 55%uint63); (15%uint63, 30%uint63); (14%uint63, 37%uint63); (13%uint63, 38%uint63); (15%uint63, 31%uint63); (18%uint63, 57%uint63); (15%uint63, 33%uint63); (15%uint63, 34%uint63); (15%uint63, 36%uint63); (13%uint63, 49%uint63); (15%uint63, 36%uint63); (13%uint63, 51%uint63); (18%uint63, 57%uint63); (14%uint63, 40%uint63); (13%uint63, 59%uint63); (14%uint63, 42%uint63); (13%uint63, 60%uint63); (18%uint63, 57%uint63); (13%uint63, 62%uint63); (18%uint63, 57%uint63); (13%uint63, 63%uint63); (19%uint63, 32%uint63); (13%uint63, 63%uint63); (14%uint63, 43%uint63); (14%uint63, 44%uint63); (22%uint63, 10%uint63); (14%uint63, 46%uint63); (14%uint63, 46%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_054_00 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1LA0LC_0LF1RB_0LF1LG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1RA0RC_0RF1LB_0RF1RG_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_01 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1LB_1LA0LD_1RF0RE_0RA1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD1RB_1RA0RD_1LF0LE_0LA1LG_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LF_1LA0RE_0RG0RF_1RD0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RF_1RA0LE_0LG0LF_1LD0RA_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LF_1LE0RA_1LC0LD_0LE0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RF_1RE0LA_1RC0RD_0RE0LG_1LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RB_1RE0RG_1LC0LA_0LB0LC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LB_1LE0LG_1RC0RA_0RB0RC_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RB_1RE1RG_1LC0LA_0LB0LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LB_1LE1LG_1RC0RA_0RB0RC_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_06 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RE_1LA1LB_1RF0RF_1LG0RD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0LE_1RA1RB_1LF0LF_1RG0LD_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_07 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1RE0LF_0LG0RF_---1RG_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1LE0RF_0RG0LF_---1LG_0LA0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_08 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1RE0RA_0LG0RF_---1RG_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1LE0LA_0RG0LF_---1LG_0LA0LG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0RD0LC_0LE1RG_1RF1LF_1LA0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LE_0LD0RC_0RE1LG_1LF1RF_1RA0LF_---1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC0RB_---0RF_1RG0RC_1LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC0LB_---0LF_1LG0LC_1RC0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RF_1RC1LE_1LC0LD_---1RG_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LF_1LC1RE_1RC0RD_---1LG_1RB1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RG_1RC1LE_1LF0LD_1LB1RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LG_1LC1RE_1RF0RD_1RB1LA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_13 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LF_1LA0RE_0RG0RF_1RD0LA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1RF_1RA0LE_0LG0LF_1LD0RA_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_14 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1RG_1LE1LA_0RB0RE_1LA0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1LG_1RE1RA_0LB0LE_1RA0LF_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_15 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0LC_1LA0RE_1RF1RE_0RC0RA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0RC_1RA0LE_1LF1LE_0LC0LA_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_16 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LF_1LA0RE_0RB0RF_1RD0LA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1RF_1RA0LE_0LB0LF_1LD0RA_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_17 : ~halts (TM_from_str "1RB1LD_0LC0LD_1RD1LB_1RE0RC_1RG0RF_0LC---_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0RD_1LD1RB_1LE0LC_1LG0LF_0RC---_1RD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_18 : ~halts (TM_from_str "1RB1LD_0LC0LD_1RD1LB_1RE0RC_1RG1RF_1RE---_1LD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0RD_1LD1RB_1LE0LC_1LG1LF_1LE---_1RD0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_19 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LD_1LB0LE_1LF1LE_0RG0LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RD_1RB0RE_1RF1RE_0LG0RA_---0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_20 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LG0RD_1RE0LE_0RF0LE_0RB1RC_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0LC_1RG0LD_1LE0RE_0LF0RE_0LB1LC_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_21 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE1LD_1LB0LG_1LA1RE_---0RE_0RG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE1RD_1RB0RG_1RA1LE_---0LE_0LG0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_22 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RD1LB_1LE0RG_0LA1LA_---1RC_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LD1RB_1RE0LG_0RA1RA_---1LC_1LF1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_23 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RG1LD_0LE0LA_1LF0RC_1LA1RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0RC1LE_0LG1RD_0RE0RA_1RF0LC_1RA1LF_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_24 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1LE_0RE1LC_1RF1RA_1RG0RF_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC---_0RD1RE_0LE1RC_1LF1LA_1LG0LF_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_25 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RB_0RE0RC_1LF0RE_0LG0RG_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LB_0LE0LC_1RF0LE_0RG0LG_0RA0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_26 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RB_0RE0RC_1LF0RE_0LG0RG_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LB_0LE0LC_1RF0LE_0RG0LG_0RA0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_27 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RF_1LB0LB_1RA0LA_0RA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LF_1RB0RB_1LA0RA_0LA1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_28 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD1RE_0LA0LB_0LF---_1LB1RG_1RF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LA_0RD1LE_0RA0RB_0RF---_1RB1LG_1LF0RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_29 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD1RE_0LA0LB_1RF---_1LB1RG_0LC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LA_0RD1LE_0RA0RB_1LF---_1RB1LG_0RC0RG") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_30 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD1RE_0LA0LB_1RF1RG_1LB1RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LA_0RD1LE_0RA0RB_1LF1LG_1RB1LE_0LD---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_31 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RF_1LE0LE_0LA0RA_---0RG_0LE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD1LF_1RE0RE_0RA0LA_---0LG_0RE1RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_32 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RF_1LE0LE_0LA0RA_---0RG_0LE1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD1LF_1RE0RE_0RA0LA_---0LG_0RE1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_33 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LC1LA_1RG1LE_1RF0RE_---0LA_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RC1RA_1LG1RE_1LF0LE_---0RA_0LC0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_34 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD1RF_1LA0LA_0RG1RA_0LG0RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD1LF_1RA0RA_0LG1LA_0RG0LC_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_35 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD1RF_1LE0LG_1LA0RD_---0RG_0LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LF_0LD1LF_1RE0RG_1RA0LD_---0LG_0RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_36 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD1RF_1LE0RB_0LA0LF_0LD1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD1LF_1RE0LB_0RA0RF_0RD1LG_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_37 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LD_1RE0LF_1LD1RC_1LA0LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RD_1LE0RF_1RD1LC_1RA0RA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_38 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LF_1LE1LF_1RB0LA_1LA0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RF_1RE1RF_1LB0RA_1RA0LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_39 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LF_1LE1LF_1RF0LA_1LA0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RF_1RE1RF_1LF0RA_1RA0LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_40 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LF_1RE0LA_1LC0RB_1LA0LE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RF_1LE0RA_1RC0LB_1RA0RE_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_41 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LF_1RE0LA_1LC0RB_1LA0LE_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RF_1LE0RA_1RC0LB_1RA0RE_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_42 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0RF_1LE1LC_0LA0LE_1RB1RC_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0LF_1RE1RC_0RA0RE_1LB1LC_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_43 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD0RF_1LE0RG_0LA0LE_---0RC_1RE1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD0LF_1RE0LG_0RA0RE_---0LC_1LE1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_44 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1LE_1LB1RG_1RF0RF_0RA1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD1RE_1RB1LG_1LF0LF_0LA1LE_---0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_45 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1LE_1LB1RG_1RF0RF_0RA1RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD1RE_1RB1LG_1LF0LF_0LA1LE_---0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_46 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RG_1LA0RF_0LE1LC_1RB0RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LG_1RA0LF_0RE1RC_1LB0LE_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_47 : ~halts (TM_from_str "1RB1LD_0RC1LF_1RD0RE_1LE0RG_0LF1LA_0RA0LA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1RF_1LD0LE_1RE0LG_0RF1RA_0LA0RA_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_48 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD0LF_0RE0RA_1RF1RG_1LC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD0RF_0LE0LA_1LF1LG_1RC1RB_0LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_49 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LA1LE_0LA0RF_0RE1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RA1RE_0RA0LF_0LE1LE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_50 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LA1LE_0LA0RF_0RE1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RA1RE_0RA0LF_0LE1LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_51 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LA1LE_0LA0RF_1RB1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RA1RE_0RA0LF_1LB1LE_---0RA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_52 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LA1LE_0LA0RF_1RB1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RA1RE_0RA0LF_1LB1LE_---0RF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_53 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LA1LE_0RC0RF_1RB1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RA1RE_0LC0LF_1LB1LE_---0RA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_54 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RG_0RE1RE_0LA0LF_1LE0RB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LG_0LE1LE_0RA0RF_1RE0LB_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_55 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RG_1LA1LE_0LA0RF_0RE1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LG_1RA1RE_0RA0LF_0LE1LE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_56 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RG_1LA1LE_0LA0RF_0RE1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LG_1RA1RE_0RA0LF_0LE1LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_57 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RG_1LA1LE_0LA0RF_1RB1RE_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LG_1RA1RE_0RA0LF_1LB1LE_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_58 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RG_1LA1LE_0LA0RF_1RB1RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LG_1RA1RE_0RA0LF_1LB1LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_59 : ~halts (TM_from_str "1RB1LD_0RC1RC_1RD1RB_1LE0RE_0RG1LF_0LA1LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LC_1LD1LB_1RE0LE_0LG1RF_0RA1RF_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_60 : ~halts (TM_from_str "1RB1LD_0RC1RD_1RD0LF_1LE1LF_1RF0LA_1LA0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LD_1LD0RF_1RE1RF_1LF0RA_1RA0LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_61 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LC0LA_0LE1LB_1RE0RF_0LD1RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RC0RA_0RE1RB_1LE0LF_0RD1LA_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_62 : ~halts (TM_from_str "1RB1LD_1LB1LC_1RD1RF_1LE0LA_1RB0RC_---1RG_1RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RB1RC_1LD1LF_1RE0RA_1LB0LC_---1LG_1LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_63 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RA1LB_1RE1LB_0RF0RA_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0RD_0LA1RB_1LE1RB_0LF0LA_---0LG_1RC1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_64 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RA1LB_1RE1LB_0RF0RA_---0RG_1LD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0RD_0LA1RB_1LE1RB_0LF0LA_---0LG_1RD1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_65 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE1RA_1RG1LB_---0RF_0RG0RA_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0RD_1LE1LA_1LG1RB_---0LF_0LG0LA_0LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_66 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RG0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LG0LC_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_67 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RD1LB_1RE0RE_---1RF_1RE0RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0RG_1LD1RB_1LE0LE_---1LF_1LE0LG_1RB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_68 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LE0LD_0LB0RF_1RD1LB_1RG1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RE0RD_0RB0LF_1LD1RB_1LG1LE_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_69 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1RA_0RG0LE_1LF0LA_0LC1LE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1LA_0LG0RE_1RF0RA_0RC1RE_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_70 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0LD_1LC1LA_1RF0LD_0RG1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RE0RD_1RC1RA_1LF0RD_0LG1LA_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_71 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF0LD_1LE0LE_1LA1RC_0RA1RG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LC_0LF0RD_1RE0RE_1RA1LC_0LA1LG_---0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_72 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF0LD_1LE0LE_1LA1RC_0RA1RG_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LC_0LF0RD_1RE0RE_1RA1LC_0LA1LG_---1RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_73 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF0RD_1LG1LE_1RE0RB_---1LD_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LC_0LF0LD_1RG1RE_1LE0LB_---1RD_0RA0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_74 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1RA_1RC0LE_0RF1LA_1RG0LG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LD_---1LA_1LC0RE_0LF1RA_1LG0RG_1RE1LF") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_75 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1RA_1RC0LE_0RF1LA_1RG1RG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LD_---1LA_1LC0RE_0LF1RA_1LG1LG_1RE1LF") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_76 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LD0LB_1RE0RC_1LA1RF_1RG0RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RD0RB_1LE0LC_1RA1LF_1LG0LA_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_77 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_1RF0RE_---1RG_0LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_1LF0LE_---1LG_0RC1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_78 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_1RF0RE_---1RG_1LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_1LF0LE_---1LG_1RA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_79 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1RG_0RD0RF_0LE---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1LG_0LD0LF_0RE---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_80 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1RG_0RD0RF_0RA---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1LG_0LD0LF_0LA---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_81 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1RG_0RD0RF_0RD---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1LG_0LD0LF_0LD---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_82 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1RG_0RD0RF_1RB---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1LG_0LD0LF_1LB---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_83 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1RG_0RD1RF_0LB---_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1LG_0LD1LF_0RB---_0RA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_84 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0LD_1LE0LE_1LA1RF_0RG0LD_0RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_---0RD_1RE0RE_1RA1LF_0LG0RD_0LA1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_85 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_1RE0LA_1RC1RD_0RG---_0RE1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RB_1LE0RA_1LC1LD_0LG---_0LE1LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_86 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RA_1LB0LE_0LC0LD_0RG0RF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LA_1RB0RE_0RC0RD_0LG0LF_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_87 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE1RA_0RC0LB_1LA0LA_0RG1RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE1LA_0LC0RB_1RA0RA_0LG1LF_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_88 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1LB_1LG1RE_1RA0RE_---1RG_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LD1RB_1RG1LE_1LA0LE_---1LG_1RA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_89 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1LC_1LA1RE_1RC0LA_---1RG_0RB0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LD1RC_1RA1LE_1LC0RA_---1LG_0LB0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_90 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RE0LD_1RE0LE_0LA0RA_1RE0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LE0RD_1LE0RE_0RA0LA_1LE0LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_91 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA0LD_1RC0LE_1RG1LF_1RA0LB_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LA0RD_1LC0RE_1LG1RF_1LA0RB_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_92 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA0LD_1RE0LF_1RA0LB_1RG1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LA0RD_1LE0RF_1LA0RB_1LG1RE_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_93 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RG0RD_1LF0RE_1LA1RC_0LB0LD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1RE_1LG0LD_1RF0LE_1RA1LC_0RB0RD_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_94 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RE0LD_1LB0RF_1LC1RD_0RG0LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1RF_1LE0RD_1RB0LF_1RC1LD_0LG0RA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_95 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RE0LD_1LB0RF_1LD1RD_0RG0LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1RF_1LE0RD_1RB0LF_1RD1LD_0LG0RA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_054_96 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA1LB_1LG0RE_---0RF_1RE1RB_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RA1RB_1RG0LE_---0LF_1LE1LB_0RC1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_054_97 : ~halts (TM_from_str "1RB1LD_1LC1RC_---1RA_1LF0RE_1RG0LD_1LA1LG_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LC_---1LA_1RF0LE_1LG0RD_1RA1RG_0LD1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_054_98 : ~halts (TM_from_str "1RB1LD_1LC1RC_0LF1LA_1RF0RE_1RG0LB_1LE0RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LC_0RF1RA_1LF0LE_1LG0RB_1RE0LD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_054_99 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LE1RA_1LB0LE_1RF1LA_0RG0RF_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1RC1LC_1RE1LA_1RB0RE_1LF1RA_0LG0LF_---1LA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
