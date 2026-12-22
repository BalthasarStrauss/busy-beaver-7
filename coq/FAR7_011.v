(* FAR7_011.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 11/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (12%uint63, 3%uint63); (7%uint63, 11%uint63); (13%uint63, 6%uint63); (15%uint63, 19%uint63); (16%uint63, 20%uint63); (13%uint63, 10%uint63); (24%uint63, 45%uint63); (26%uint63, 48%uint63); (17%uint63, 22%uint63); (15%uint63, 19%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (33%uint63, 48%uint63); (18%uint63, 6%uint63); (13%uint63, 21%uint63); (13%uint63, 28%uint63); (12%uint63, 14%uint63); (23%uint63, 35%uint63); (15%uint63, 19%uint63); (56%uint63, 22%uint63); (15%uint63, 19%uint63); (32%uint63, 6%uint63); (13%uint63, 27%uint63); (49%uint63, 48%uint63); (13%uint63, 29%uint63); (39%uint63, 34%uint63); (56%uint63, 22%uint63); (42%uint63, 36%uint63); (43%uint63, 37%uint63); (44%uint63, 38%uint63); (12%uint63, 25%uint63); (13%uint63, 30%uint63); (15%uint63, 19%uint63); (61%uint63, 55%uint63); (15%uint63, 19%uint63); (15%uint63, 19%uint63); (15%uint63, 19%uint63); (13%uint63, 28%uint63); (44%uint63, 38%uint63); (44%uint63, 38%uint63); (13%uint63, 28%uint63); (13%uint63, 28%uint63); (13%uint63, 28%uint63); (15%uint63, 19%uint63); (26%uint63, 48%uint63); (26%uint63, 48%uint63); (15%uint63, 19%uint63); (13%uint63, 31%uint63); (49%uint63, 48%uint63); (33%uint63, 48%uint63); (33%uint63, 48%uint63); (26%uint63, 48%uint63); (33%uint63, 48%uint63); (61%uint63, 55%uint63); (13%uint63, 28%uint63); (26%uint63, 48%uint63); (26%uint63, 48%uint63); (26%uint63, 48%uint63); (32%uint63, 6%uint63); (32%uint63, 6%uint63); (33%uint63, 48%uint63); (33%uint63, 48%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (60%uint63, 3%uint63); (17%uint63, 7%uint63); (61%uint63, 6%uint63); (9%uint63, 45%uint63); (27%uint63, 8%uint63); (11%uint63, 45%uint63); (12%uint63, 45%uint63); (61%uint63, 10%uint63); (28%uint63, 31%uint63); (61%uint63, 13%uint63); (61%uint63, 14%uint63); (29%uint63, 32%uint63); (30%uint63, 33%uint63); (39%uint63, 38%uint63); (18%uint63, 45%uint63); (62%uint63, 23%uint63); (61%uint63, 15%uint63); (34%uint63, 45%uint63); (35%uint63, 45%uint63); (36%uint63, 45%uint63); (37%uint63, 45%uint63); (27%uint63, 16%uint63); (48%uint63, 46%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (63%uint63, 40%uint63); (63%uint63, 41%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (50%uint63, 45%uint63); (51%uint63, 45%uint63); (52%uint63, 45%uint63); (61%uint63, 24%uint63); (61%uint63, 25%uint63); (61%uint63, 26%uint63); (61%uint63, 26%uint63); (53%uint63, 45%uint63); (63%uint63, 54%uint63); (27%uint63, 19%uint63); (27%uint63, 20%uint63); (27%uint63, 21%uint63); (27%uint63, 22%uint63); (37%uint63, 45%uint63); (9%uint63, 45%uint63); (59%uint63, 45%uint63); (59%uint63, 45%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (61%uint63, 55%uint63); (61%uint63, 56%uint63); (61%uint63, 57%uint63); (61%uint63, 58%uint63); (27%uint63, 44%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (30%uint63, 33%uint63); (61%uint63, 58%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (2%uint63, 3%uint63); (17%uint63, 7%uint63); (10%uint63, 40%uint63); (2%uint63, 6%uint63); (19%uint63, 8%uint63); (13%uint63, 40%uint63); (14%uint63, 40%uint63); (21%uint63, 20%uint63); (2%uint63, 9%uint63); (22%uint63, 23%uint63); (25%uint63, 24%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (39%uint63, 34%uint63); (18%uint63, 40%uint63); (2%uint63, 33%uint63); (2%uint63, 15%uint63); (2%uint63, 41%uint63); (51%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (52%uint63, 40%uint63); (53%uint63, 40%uint63); (2%uint63, 44%uint63); (35%uint63, 40%uint63); (36%uint63, 40%uint63); (37%uint63, 40%uint63); (38%uint63, 40%uint63); (48%uint63, 46%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (19%uint63, 16%uint63); (54%uint63, 40%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 32%uint63); (2%uint63, 50%uint63); (10%uint63, 59%uint63); (19%uint63, 26%uint63); (19%uint63, 27%uint63); (19%uint63, 28%uint63); (19%uint63, 29%uint63); (38%uint63, 40%uint63); (54%uint63, 40%uint63); (54%uint63, 40%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (19%uint63, 45%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (25%uint63, 24%uint63); (25%uint63, 24%uint63); (25%uint63, 24%uint63); (25%uint63, 24%uint63); (10%uint63, 59%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (57%uint63, 5%uint63); (58%uint63, 6%uint63); (9%uint63, 40%uint63); (17%uint63, 7%uint63); (26%uint63, 8%uint63); (10%uint63, 40%uint63); (11%uint63, 40%uint63); (58%uint63, 12%uint63); (58%uint63, 13%uint63); (58%uint63, 14%uint63); (29%uint63, 21%uint63); (31%uint63, 24%uint63); (33%uint63, 25%uint63); (16%uint63, 40%uint63); (58%uint63, 18%uint63); (60%uint63, 34%uint63); (39%uint63, 35%uint63); (27%uint63, 40%uint63); (28%uint63, 40%uint63); (46%uint63, 40%uint63); (30%uint63, 40%uint63); (32%uint63, 40%uint63); (48%uint63, 40%uint63); (50%uint63, 40%uint63); (63%uint63, 41%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (63%uint63, 43%uint63); (58%uint63, 38%uint63); (63%uint63, 44%uint63); (58%uint63, 38%uint63); (63%uint63, 45%uint63); (26%uint63, 15%uint63); (51%uint63, 40%uint63); (52%uint63, 47%uint63); (53%uint63, 49%uint63); (53%uint63, 49%uint63); (63%uint63, 54%uint63); (9%uint63, 56%uint63); (26%uint63, 19%uint63); (32%uint63, 40%uint63); (26%uint63, 20%uint63); (26%uint63, 22%uint63); (26%uint63, 23%uint63); (58%uint63, 59%uint63); (55%uint63, 40%uint63); (58%uint63, 61%uint63); (55%uint63, 40%uint63); (58%uint63, 62%uint63); (58%uint63, 62%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (26%uint63, 42%uint63); (58%uint63, 62%uint63); (9%uint63, 56%uint63); (57%uint63, 5%uint63); (57%uint63, 5%uint63); (33%uint63, 25%uint63); (57%uint63, 5%uint63); (33%uint63, 25%uint63); (33%uint63, 25%uint63); (57%uint63, 5%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (60%uint63, 3%uint63); (17%uint63, 7%uint63); (62%uint63, 6%uint63); (10%uint63, 40%uint63); (30%uint63, 8%uint63); (13%uint63, 40%uint63); (14%uint63, 40%uint63); (31%uint63, 26%uint63); (62%uint63, 9%uint63); (32%uint63, 28%uint63); (33%uint63, 29%uint63); (62%uint63, 11%uint63); (62%uint63, 12%uint63); (45%uint63, 38%uint63); (18%uint63, 40%uint63); (63%uint63, 27%uint63); (62%uint63, 15%uint63); (49%uint63, 46%uint63); (50%uint63, 47%uint63); (50%uint63, 47%uint63); (34%uint63, 40%uint63); (35%uint63, 40%uint63); (36%uint63, 40%uint63); (37%uint63, 40%uint63); (48%uint63, 40%uint63); (30%uint63, 16%uint63); (51%uint63, 40%uint63); (52%uint63, 40%uint63); (63%uint63, 41%uint63); (63%uint63, 42%uint63); (63%uint63, 43%uint63); (63%uint63, 44%uint63); (62%uint63, 19%uint63); (62%uint63, 20%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (53%uint63, 40%uint63); (37%uint63, 40%uint63); (10%uint63, 61%uint63); (30%uint63, 22%uint63); (30%uint63, 23%uint63); (30%uint63, 24%uint63); (30%uint63, 25%uint63); (63%uint63, 54%uint63); (59%uint63, 40%uint63); (59%uint63, 40%uint63); (62%uint63, 55%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (62%uint63, 56%uint63); (62%uint63, 57%uint63); (62%uint63, 58%uint63); (30%uint63, 39%uint63); (33%uint63, 29%uint63); (33%uint63, 29%uint63); (33%uint63, 29%uint63); (33%uint63, 29%uint63); (62%uint63, 58%uint63); (60%uint63, 3%uint63); (10%uint63, 61%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (2%uint63, 3%uint63); (17%uint63, 7%uint63); (2%uint63, 6%uint63); (10%uint63, 46%uint63); (29%uint63, 8%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (30%uint63, 19%uint63); (2%uint63, 9%uint63); (31%uint63, 20%uint63); (32%uint63, 21%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (40%uint63, 33%uint63); (18%uint63, 46%uint63); (2%uint63, 34%uint63); (2%uint63, 15%uint63); (50%uint63, 46%uint63); (51%uint63, 46%uint63); (52%uint63, 46%uint63); (48%uint63, 45%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (35%uint63, 46%uint63); (36%uint63, 46%uint63); (37%uint63, 46%uint63); (38%uint63, 46%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (53%uint63, 46%uint63); (29%uint63, 16%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (2%uint63, 24%uint63); (29%uint63, 25%uint63); (2%uint63, 54%uint63); (29%uint63, 26%uint63); (29%uint63, 27%uint63); (29%uint63, 28%uint63); (38%uint63, 46%uint63); (63%uint63, 46%uint63); (10%uint63, 62%uint63); (63%uint63, 46%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (29%uint63, 44%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (10%uint63, 62%uint63); (2%uint63, 58%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (14%uint63, 3%uint63); (56%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (17%uint63, 9%uint63); (18%uint63, 10%uint63); (60%uint63, 23%uint63); (25%uint63, 12%uint63); (28%uint63, 13%uint63); (22%uint63, 15%uint63); (56%uint63, 29%uint63); (56%uint63, 34%uint63); (4%uint63, 11%uint63); (41%uint63, 20%uint63); (32%uint63, 21%uint63); (4%uint63, 31%uint63); (4%uint63, 33%uint63); (35%uint63, 24%uint63); (56%uint63, 43%uint63); (53%uint63, 27%uint63); (4%uint63, 37%uint63); (60%uint63, 38%uint63); (54%uint63, 30%uint63); (4%uint63, 16%uint63); (45%uint63, 36%uint63); (56%uint63, 50%uint63); (4%uint63, 19%uint63); (60%uint63, 23%uint63); (56%uint63, 52%uint63); (18%uint63, 63%uint63); (4%uint63, 44%uint63); (18%uint63, 63%uint63); (60%uint63, 23%uint63); (4%uint63, 46%uint63); (62%uint63, 40%uint63); (18%uint63, 63%uint63); (60%uint63, 57%uint63); (55%uint63, 47%uint63); (56%uint63, 61%uint63); (4%uint63, 26%uint63); (58%uint63, 49%uint63); (60%uint63, 23%uint63); (18%uint63, 63%uint63); (4%uint63, 59%uint63); (18%uint63, 63%uint63); (62%uint63, 51%uint63); (58%uint63, 49%uint63); (62%uint63, 51%uint63); (60%uint63, 23%uint63); (56%uint63, 61%uint63); (60%uint63, 23%uint63); (4%uint63, 39%uint63); (4%uint63, 42%uint63); (4%uint63, 59%uint63); (4%uint63, 11%uint63); (60%uint63, 57%uint63); (4%uint63, 59%uint63); (18%uint63, 63%uint63); (4%uint63, 11%uint63); (60%uint63, 23%uint63); (4%uint63, 48%uint63); (28%uint63, 13%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (19%uint63, 3%uint63); (19%uint63, 9%uint63); (4%uint63, 5%uint63); (16%uint63, 8%uint63); (4%uint63, 7%uint63); (18%uint63, 10%uint63); (26%uint63, 13%uint63); (19%uint63, 25%uint63); (27%uint63, 14%uint63); (23%uint63, 12%uint63); (41%uint63, 21%uint63); (19%uint63, 30%uint63); (19%uint63, 36%uint63); (28%uint63, 20%uint63); (4%uint63, 32%uint63); (33%uint63, 22%uint63); (4%uint63, 34%uint63); (4%uint63, 11%uint63); (54%uint63, 31%uint63); (19%uint63, 44%uint63); (56%uint63, 35%uint63); (4%uint63, 38%uint63); (43%uint63, 29%uint63); (19%uint63, 37%uint63); (4%uint63, 15%uint63); (4%uint63, 17%uint63); (4%uint63, 45%uint63); (59%uint63, 42%uint63); (19%uint63, 25%uint63); (19%uint63, 51%uint63); (18%uint63, 61%uint63); (4%uint63, 48%uint63); (18%uint63, 62%uint63); (19%uint63, 53%uint63); (19%uint63, 25%uint63); (19%uint63, 50%uint63); (18%uint63, 63%uint63); (52%uint63, 46%uint63); (57%uint63, 47%uint63); (4%uint63, 24%uint63); (19%uint63, 60%uint63); (4%uint63, 58%uint63); (19%uint63, 25%uint63); (18%uint63, 63%uint63); (59%uint63, 55%uint63); (59%uint63, 55%uint63); (18%uint63, 63%uint63); (57%uint63, 47%uint63); (19%uint63, 50%uint63); (19%uint63, 25%uint63); (4%uint63, 58%uint63); (19%uint63, 25%uint63); (4%uint63, 39%uint63); (19%uint63, 60%uint63); (4%uint63, 40%uint63); (4%uint63, 58%uint63); (18%uint63, 63%uint63); (4%uint63, 49%uint63); (19%uint63, 25%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63); (27%uint63, 14%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (8%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (31%uint63, 4%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 7%uint63); (35%uint63, 9%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (39%uint63, 21%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (43%uint63, 42%uint63); (20%uint63, 29%uint63); (35%uint63, 9%uint63); (54%uint63, 23%uint63); (30%uint63, 3%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (35%uint63, 9%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (37%uint63, 40%uint63); (15%uint63, 24%uint63); (15%uint63, 24%uint63); (33%uint63, 6%uint63); (37%uint63, 40%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (43%uint63, 42%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (43%uint63, 42%uint63); (32%uint63, 47%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (30%uint63, 3%uint63); (8%uint63, 22%uint63); (10%uint63, 23%uint63); (31%uint63, 4%uint63); (12%uint63, 24%uint63); (14%uint63, 25%uint63); (32%uint63, 6%uint63); (16%uint63, 26%uint63); (33%uint63, 7%uint63); (18%uint63, 27%uint63); (34%uint63, 9%uint63); (19%uint63, 28%uint63); (35%uint63, 11%uint63); (20%uint63, 29%uint63); (36%uint63, 13%uint63); (20%uint63, 29%uint63); (37%uint63, 15%uint63); (38%uint63, 17%uint63); (38%uint63, 17%uint63); (39%uint63, 21%uint63); (53%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (30%uint63, 3%uint63); (31%uint63, 41%uint63); (33%uint63, 61%uint63); (40%uint63, 23%uint63); (33%uint63, 61%uint63); (33%uint63, 61%uint63); (33%uint63, 61%uint63); (33%uint63, 61%uint63); (33%uint63, 61%uint63); (31%uint63, 41%uint63); (31%uint63, 41%uint63); (12%uint63, 24%uint63); (51%uint63, 27%uint63); (37%uint63, 15%uint63); (12%uint63, 24%uint63); (31%uint63, 60%uint63); (12%uint63, 24%uint63); (16%uint63, 26%uint63); (31%uint63, 60%uint63); (31%uint63, 60%uint63); (31%uint63, 41%uint63); (16%uint63, 26%uint63); (42%uint63, 23%uint63); (14%uint63, 25%uint63); (31%uint63, 60%uint63); (31%uint63, 60%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (12%uint63, 3%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (20%uint63, 3%uint63); (20%uint63, 3%uint63); (53%uint63, 31%uint63); (54%uint63, 32%uint63); (55%uint63, 33%uint63); (56%uint63, 34%uint63); (57%uint63, 35%uint63); (58%uint63, 36%uint63); (59%uint63, 37%uint63); (61%uint63, 38%uint63); (61%uint63, 38%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 41%uint63); (12%uint63, 11%uint63); (60%uint63, 3%uint63); (62%uint63, 3%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (12%uint63, 42%uint63); (63%uint63, 3%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (2%uint63, 11%uint63); (3%uint63, 11%uint63); (4%uint63, 11%uint63); (5%uint63, 11%uint63); (6%uint63, 11%uint63); (7%uint63, 11%uint63); (8%uint63, 11%uint63); (9%uint63, 11%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63); (54%uint63, 12%uint63); (55%uint63, 13%uint63); (56%uint63, 14%uint63); (57%uint63, 15%uint63); (60%uint63, 16%uint63); (62%uint63, 17%uint63); (63%uint63, 18%uint63); (63%uint63, 19%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (45%uint63, 11%uint63); (48%uint63, 11%uint63); (49%uint63, 11%uint63); (50%uint63, 11%uint63); (51%uint63, 11%uint63); (52%uint63, 11%uint63); (53%uint63, 11%uint63); (35%uint63, 11%uint63); (36%uint63, 11%uint63); (53%uint63, 11%uint63); (10%uint63, 11%uint63); (38%uint63, 11%uint63); (41%uint63, 11%uint63); (41%uint63, 11%uint63); (58%uint63, 11%uint63); (59%uint63, 11%uint63); (28%uint63, 11%uint63); (61%uint63, 11%uint63); (29%uint63, 11%uint63); (32%uint63, 11%uint63); (61%uint63, 11%uint63); (33%uint63, 11%uint63); (34%uint63, 11%uint63); (34%uint63, 11%uint63); (37%uint63, 11%uint63); (31%uint63, 11%uint63); (31%uint63, 11%uint63); (39%uint63, 11%uint63); (40%uint63, 11%uint63); (42%uint63, 11%uint63); (43%uint63, 11%uint63); (44%uint63, 11%uint63); (44%uint63, 11%uint63); (21%uint63, 11%uint63); (22%uint63, 11%uint63); (23%uint63, 11%uint63); (24%uint63, 11%uint63); (46%uint63, 11%uint63); (47%uint63, 11%uint63); (25%uint63, 11%uint63); (47%uint63, 11%uint63); (26%uint63, 11%uint63); (27%uint63, 11%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (2%uint63, 11%uint63); (3%uint63, 11%uint63); (4%uint63, 11%uint63); (5%uint63, 11%uint63); (6%uint63, 11%uint63); (7%uint63, 11%uint63); (8%uint63, 11%uint63); (9%uint63, 11%uint63); (10%uint63, 11%uint63); (10%uint63, 11%uint63); (53%uint63, 12%uint63); (56%uint63, 13%uint63); (58%uint63, 14%uint63); (60%uint63, 15%uint63); (61%uint63, 16%uint63); (62%uint63, 17%uint63); (63%uint63, 18%uint63); (63%uint63, 19%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (50%uint63, 11%uint63); (51%uint63, 11%uint63); (52%uint63, 11%uint63); (54%uint63, 11%uint63); (41%uint63, 11%uint63); (42%uint63, 11%uint63); (55%uint63, 11%uint63); (57%uint63, 11%uint63); (10%uint63, 11%uint63); (59%uint63, 11%uint63); (43%uint63, 11%uint63); (59%uint63, 11%uint63); (44%uint63, 11%uint63); (44%uint63, 11%uint63); (25%uint63, 11%uint63); (26%uint63, 11%uint63); (31%uint63, 11%uint63); (33%uint63, 11%uint63); (34%uint63, 11%uint63); (34%uint63, 11%uint63); (47%uint63, 11%uint63); (48%uint63, 11%uint63); (49%uint63, 11%uint63); (49%uint63, 11%uint63); (29%uint63, 11%uint63); (29%uint63, 11%uint63); (45%uint63, 11%uint63); (46%uint63, 11%uint63); (46%uint63, 11%uint63); (35%uint63, 11%uint63); (36%uint63, 11%uint63); (37%uint63, 11%uint63); (21%uint63, 11%uint63); (38%uint63, 11%uint63); (39%uint63, 11%uint63); (22%uint63, 11%uint63); (40%uint63, 11%uint63); (23%uint63, 11%uint63); (40%uint63, 11%uint63); (24%uint63, 11%uint63); (27%uint63, 11%uint63); (28%uint63, 11%uint63); (30%uint63, 11%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_011_00 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RF1RA_0RA1RG_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LF1LA_0LA1LG_0RA1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_01 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RF1RA_0RA1RG_0LG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LF1LA_0LA1LG_0RG0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_02 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RF1RA_0RA1RG_0LG1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LF1LA_0LA1LG_0RG1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RG0RF_1RA1RG_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LG0LF_1LA1LG_0LA1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LC1LD_1LA0LA_1RB0RF_0RG1RF_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RC1RD_1RA0RA_1LB0LF_0LG1LF_---0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD---_1RB1LD_1RG0LF_1LE1LA_1RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD---_1LB1RD_1LG0RF_1RE1RA_1LA1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RF_0LE1LD_0LF1RE_1RG0LC_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0LF_0RE1RD_0RF1LE_1LG0RC_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RG_1LB1LE_1LD1LA_1RA0LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1LG_1RB1RE_1RD1RA_1LA0RE_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RG_1RC1LE_1LD1LA_1RA0LE_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1LG_1LC1RE_1RD1RA_1LA0RE_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_09 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD---_0RE1LD_1LF1LA_1RG0LE_1RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD---_0LE1RD_1RF1RA_1LG0RE_1LA1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_10 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RC_1LF1LE_0LC0LD_1RG1LA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LC_1RF1RE_0RC0RD_1LG1RA_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_11 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RE_1LF1LC_0RG0LA_1RB1LA_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LE_1RF1RC_0LG0RA_1LB1RA_---1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_12 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RE_1RF1LC_0RD0LA_---0LG_1RB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LE_1LF1RC_0LD0RA_---0RG_1LB1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_13 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RF_1LB0LE_0LC0RB_1RG1RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LF_1RB0RE_0RC0LB_1LG1LA_0LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_14 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LA---_1RE0RF_1RA1RD_1RD1LG_0LF0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RD_0RA---_1LE0LF_1LA1LD_1LD1RG_0RF0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_15 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LA---_1RE0RG_1RA0RF_0LG0LD_1RD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RD_0RA---_1LE0LG_1LA0LF_0RG0RD_1LD1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_16 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LD_0RE0LA_1LF0RG_1LA---_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RD_0LE0RA_1RF0LG_1RA---_1LF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_17 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0LA_1RE1RF_1LC0LC_0RB1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RE_0LD0RA_1LE1LF_1RC0RC_0LB1LG_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_18 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD1RE_0LA1LD_1LF0RF_1RG1RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD1LE_0RA1RD_1RF0LF_1LG1LA_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_19 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0RG_1LE0LB_0LA0RE_1LD1LF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0LG_1RE0RB_0RA0LE_1RD1RF_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_20 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RE_---0LA_0RD0RG_1LA1LB_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LE_---0RA_0LD0LG_1RA1RB_0RA0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_21 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RE_---0LA_0RD0RG_1LA1LB_1LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LE_---0RA_0LD0LG_1RA1RB_1RE0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_22 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RE_---0LA_0RD1RB_1LG0RE_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LE_---0RA_0LD1LB_1RG0LE_1RB0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_23 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RE_---0LA_0RD1RG_1LA1LB_1RC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LE_---0RA_0LD1LG_1RA1RB_1LC1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_24 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA1RG_1LE0RB_0RA1LF_1LA0RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA1LG_1RE0LB_0LA1RF_1RA0LG_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_25 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0RG_0LE1RA_1LF---_0RB0LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD0LG_0RE1LA_1RF---_0LB0RG_0RF0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_26 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_---1LE_1LG0RF_1RD1RB_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_---1RE_1RG0LF_1LD1LB_1LA0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_27 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_1RF1LE_0RF0LC_---1RG_1RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_1LF1RE_0LF0RC_---1LG_1LB1RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_28 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_1RF1LE_0RG0LC_---1RA_1LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_1LF1RE_0LG0RC_---1LA_1RE1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_011_29 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_1RF1LE_0RG0LC_---1RA_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_1LF1RE_0LG0RC_---1LA_1LD0RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_30 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_1RF1LE_0RG0LC_---1RA_1RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_1LF1RE_0LG0RC_---1LA_1LD1LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_31 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_1RF1LE_0RG0LC_1RB0LG_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_1LF1RE_0LG0RC_1LB0RG_---1LD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_32 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LC_0LA0RF_1RG0RF_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RC_0RA0LF_1LG0LF_---1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_33 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LC_0LA1RF_0RG0RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RC_0RA1LF_0LG0LA_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_34 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LC_0LA1RF_1RD0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RC_0RA1LF_1LD0LG_1LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_35 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LC_0LA1RF_1RD0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RC_0RA1LF_1LD0LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_36 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LC_0LA1RF_1RG0RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RC_0RA1LF_1LG0LA_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_37 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LD_0LC0RF_0RG---_1RA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RD_0RC0LF_0LG---_1LA1RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_38 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RB_1LA0LD_0LC0RF_0RG---_1RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LB_1RA0RD_0RC0LF_0LG---_1LA1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_39 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RF_1RC1LE_1LC0LD_---1RG_1LB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LF_1LC1RE_1RC0RD_---1LG_1RB1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_40 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RG_1LB1LE_0LF1LA_1LD1LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LG_1RB1RE_0RF1RA_1RD1RC_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_41 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RG_0LA1RA_1LF---_0RB0LG_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LG_0RA1LA_1RF---_0LB0RG_0RF0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_42 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0LF_1RE0RD_1LC0RG_1LD0LE_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0RF_1LE0LD_1RC0LG_1RD0RE_1LD0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_43 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LC_1LE0LF_1RF0RC_1RA0RG_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RC_1RE0RF_1LF0LC_1LA0LG_0LE0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_44 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_1LC0RF_1LD0LF_1RD0RG_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA---_1LD1RE_1RC0LF_1RD0RF_1LD0LG_1LA1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_45 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_1RA1RF_1LG0LF_1RG0RD_1LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA---_1LD1RE_1LA1LF_1RG0RF_1LG0LD_1RC0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_46 : ~halts (TM_from_str "1RB0LC_0LA0RA_1RD0LF_1RE0LB_1RF1RG_1LA1LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LA_1LD0RF_1LE0RB_1LF1LG_1RA1RD_0LF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_47 : ~halts (TM_from_str "1RB0LC_0LA0RA_1RD0LF_1RE0LB_1RF1RG_1LA1LD_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LA_1LD0RF_1LE0RB_1LF1LG_1RA1RD_1LC---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_48 : ~halts (TM_from_str "1RB0LC_0LA0RA_1RD1LD_1RE0LF_0RF1LD_1LB0RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LA_1LD1RD_1LE0RF_0LF1RD_1RB0LG_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_49 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LB_1RE0RC_0RF1RD_1RC0RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RB_1LE0LC_0LF1LD_1LC0LG_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_50 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LB_1RE0RG_0RF1RD_1RC0RB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RB_1LE0LG_0LF1LD_1LC0LB_1RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_51 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LB_1RE1RG_0RF1RD_1RC0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RB_1LE1LG_0LF1LD_1LC0LB_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_52 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LB_1RE1RG_0RF1RD_1RC1RB_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RB_1LE1LG_0LF1LD_1LC1LB_1RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_53 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LE_1RC0RE_1LA0RF_1RG1RD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RE_1LC0LE_1RA0LF_1LG1LD_---0LA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_54 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD0RG_1LA0LF_1RD---_1LC1RE_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD0LG_1RA0RF_1LD---_1RC1LE_0LC0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_55 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD0RG_1LA0LF_1RD---_1LC1RE_0RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD0LG_1RA0RF_1LD---_1RC1LE_0LC1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_56 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1LA_1LE0RD_1RA1LD_0RG---_1RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD1RA_1RE0LD_1LA1RD_0LG---_1LE1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_57 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LE_0RB0RC_0RG0RF_1RE---_1RC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0RE_0LB0LC_0LG0LF_1LE---_1LC1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_58 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LE_0RB0RC_0RG0RF_1RE---_1RC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0RE_0LB0LC_0LG0LF_1LE---_1LC1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_59 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LF_0RE---_1RF1LG_0RG1RE_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA1RF_0LE---_1LF1RG_0LG1LE_1LC0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_60 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LB_0RE---_0RF0LF_0RG1RB_1LG1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RA1LE_1LD1RB_0LE---_0LF0RF_0LG1LB_1RG1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_61 : ~halts (TM_from_str "1RB0LC_0LC0LE_0RD1RD_1LE1RG_1RF1LB_0RG0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0RE_0LD1LD_1RE1LG_1LF1RB_0LG0LA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_62 : ~halts (TM_from_str "1RB0LC_0LC0LE_1LD1RD_1LE1RG_1RF1LB_0RG0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0RE_1RD1LD_1RE1LG_1LF1RB_0LG0LA_---0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_63 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1RD_1LE---_0RG0LF_0LB1LG_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1LD_1RE---_0LG0RF_0RB1RG_1LA0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_64 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA0RF_1RC0RD_1RG1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RA1RD_1RA0LF_1LC0LD_1LG1LE_---0LA") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_65 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LC0RE_0RA0RF_0RG1LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RA1RD_1RC0LE_0LA0LF_0LG1RB_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_66 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LF1LD_1LA0RB_1RG0RC_0LD1LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RF1RD_1RA0LB_1LG0LC_0RD1RF_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_67 : ~halts (TM_from_str "1RB0LC_0LC0RF_0LD1LB_1RE1LA_1LD1RA_0LF1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC0LF_0RD1RB_1LE1RA_1RD1LA_0RF1LG_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_68 : ~halts (TM_from_str "1RB0LC_0LC1RA_1LF1RD_0RE---_0RF1RF_1RC0LG_0LC1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LA_1RF1LD_0LE---_0LF1LF_1LC0RG_0RC1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_69 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1LD_1LC0LG_1RG0RF_---1RE_0RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA1RD_1RC0RG_1LG0LF_---1LE_0LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_011_70 : ~halts (TM_from_str "1RB0LC_0LC1RF_---1RD_1LE0RG_1LF0LD_1RD1RA_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_---1LD_1RE0LG_1RF0RD_1LD1LA_0LC1LA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_71 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA0LD_0RE0RG_1RC1LF_0RB0RC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA0RD_0LE0LG_1LC1RF_0LB0LC_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_72 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA0LD_0RE0RG_1RC1RF_0RB0RC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA0RD_0LE0LG_1LC1LF_0LB0LC_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_73 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1LD_0RD0RE_1LB1RG_0LE0RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA1RD_0LD0LE_1RB1LG_0RE0LC_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_74 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1LD_0RD0RE_1LB1RG_0RB0RC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA1RD_0LD0LE_1RB1LG_0LB0LC_0RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_75 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1LD_0RD0RE_1LB1RG_0RB0RC_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA1RD_0LD0LE_1RB1LG_0LB0LC_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_76 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LA1LD_0RE0RB_---0RF_1LB1RD_1LF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RA1RD_0LE0LB_---0LF_1RB1LD_1RF0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_77 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE0RG_1LF1LD_0LA0RA_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LC_1RE0LG_1RF1RD_0RA0LA_0LF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_78 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RE_1LE1RB_0LA0LF_1LG1LC_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LE_1RE1LB_0RA0RF_1RG1RC_1LA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_79 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LG_1LE0RD_1LF1RE_1RA0LF_1LC0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RG_1RE0LD_1RF1LE_1LA0RF_1RC0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_80 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1RE_1LD0LE_0RF0LG_1RC0RA_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC---_1LD1LE_1RD0RE_0LF0RG_1LC0LA_0RA0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_81 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LA_1RF1LC_0RG0RE_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RA_1LF1RC_0LG0LE_---1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_82 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LA_1RF1LC_1RG0RE_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RA_1LF1RC_1LG0LE_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_83 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LA_1RF1LC_1RG1RD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RA_1LF1RC_1LG1LD_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_84 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RE_1LE0LD_1RG1RF_---1LA_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LE_1RE0RD_1LG1LF_---1RA_1LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_85 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RE_1LE0LD_1RG1RF_---1LB_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LE_1RE0RD_1LG1LF_---1RB_1LD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_86 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RG_0LE0LA_1LB0LF_0RD0RF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LG_0RE0RA_1RB0RF_0LD0LF_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_87 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD1RC_1LD1RE_0RG1LF_---0LA_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RE_0RD1LC_1RD1LE_0LG1RF_---0RA_0LB0LA") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_88 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RE_0LA0LD_0RA1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LE_0RA0RD_0LA1LF_0LG---_0RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_89 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RE_0LA0LD_0RA1RF_0RG---_1LE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LE_0RA0RD_0LA1LF_0LG---_1RE1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_011_90 : ~halts (TM_from_str "1RB0LC_0RC0LF_0LD1RC_1LE1RF_1LE0LA_0RG---_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0RF_0RD1LC_1RE1LF_1RE0RA_0LG---_0LB0LA") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_91 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RE_1LE0LG_1LG1RF_---0RD_1LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0LE_1RE0RG_1RG1LF_---0LD_1RA1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_011_92 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LA1LC_1RD0RG_0LA0RB_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD0LF_1RA1RC_1LD0LG_0RA0LB_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_011_93 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LA0LE_1LC1RB_1RG1RB_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RA0RE_1RC1LB_1LG1LB_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_94 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LG_0LE0RE_1RG1LA_0RD---_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0RG_0RE0LE_1LG1RA_0LD---_1LA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_95 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_0LA0LD_0RA0RG_0LC1RE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_0RA0RD_0LA0LG_0RC1LE_1RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_96 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_0LA0LD_0RA0RG_1LE1RE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_0RA0RD_0LA0LG_1RE1LE_1RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_97 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_0LA0LD_0RA1RG_0LC1RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_0RA0RD_0LA1LG_0RC1LE_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_98 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_0LA0LD_0RA1RG_1LE1RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_0RA0RD_0LA1LG_1RE1LE_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_011_99 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LG_1LE---_0LG1LF_1RA0RF_1LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RC_0LC0LF_1LD1RG_1RE---_0RG1RF_1LA0LF_1RA1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
