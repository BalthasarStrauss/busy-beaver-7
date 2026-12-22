(* FAR7_024.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 24/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (9%uint63, 16%uint63); (13%uint63, 7%uint63); (56%uint63, 3%uint63); (57%uint63, 6%uint63); (19%uint63, 8%uint63); (10%uint63, 39%uint63); (17%uint63, 39%uint63); (57%uint63, 11%uint63); (57%uint63, 12%uint63); (21%uint63, 29%uint63); (22%uint63, 32%uint63); (57%uint63, 14%uint63); (19%uint63, 15%uint63); (58%uint63, 39%uint63); (9%uint63, 16%uint63); (57%uint63, 18%uint63); (22%uint63, 40%uint63); (57%uint63, 20%uint63); (19%uint63, 38%uint63); (57%uint63, 23%uint63); (57%uint63, 24%uint63); (19%uint63, 41%uint63); (19%uint63, 42%uint63); (57%uint63, 27%uint63); (57%uint63, 28%uint63); (19%uint63, 51%uint63); (19%uint63, 52%uint63); (17%uint63, 39%uint63); (57%uint63, 33%uint63); (57%uint63, 33%uint63); (17%uint63, 39%uint63); (19%uint63, 52%uint63); (13%uint63, 36%uint63); (13%uint63, 37%uint63); (59%uint63, 39%uint63); (60%uint63, 39%uint63); (58%uint63, 39%uint63); (9%uint63, 16%uint63); (17%uint63, 39%uint63); (58%uint63, 39%uint63); (58%uint63, 39%uint63); (60%uint63, 39%uint63); (60%uint63, 39%uint63); (60%uint63, 39%uint63); (60%uint63, 39%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (13%uint63, 46%uint63); (58%uint63, 39%uint63); (58%uint63, 39%uint63); (60%uint63, 39%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (56%uint63, 34%uint63); (56%uint63, 35%uint63); (57%uint63, 63%uint63); (57%uint63, 61%uint63); (57%uint63, 62%uint63); (25%uint63, 32%uint63); (26%uint63, 32%uint63); (22%uint63, 40%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (9%uint63, 17%uint63); (43%uint63, 4%uint63); (13%uint63, 7%uint63); (52%uint63, 6%uint63); (19%uint63, 8%uint63); (10%uint63, 38%uint63); (16%uint63, 38%uint63); (52%uint63, 11%uint63); (52%uint63, 12%uint63); (20%uint63, 30%uint63); (21%uint63, 31%uint63); (52%uint63, 14%uint63); (19%uint63, 15%uint63); (58%uint63, 38%uint63); (52%uint63, 18%uint63); (9%uint63, 17%uint63); (21%uint63, 42%uint63); (52%uint63, 22%uint63); (52%uint63, 23%uint63); (52%uint63, 24%uint63); (19%uint63, 39%uint63); (19%uint63, 40%uint63); (19%uint63, 41%uint63); (19%uint63, 53%uint63); (19%uint63, 54%uint63); (52%uint63, 25%uint63); (52%uint63, 26%uint63); (19%uint63, 54%uint63); (16%uint63, 38%uint63); (16%uint63, 38%uint63); (52%uint63, 29%uint63); (52%uint63, 29%uint63); (13%uint63, 36%uint63); (13%uint63, 37%uint63); (59%uint63, 38%uint63); (60%uint63, 38%uint63); (9%uint63, 17%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (16%uint63, 38%uint63); (43%uint63, 34%uint63); (13%uint63, 48%uint63); (13%uint63, 49%uint63); (13%uint63, 50%uint63); (13%uint63, 51%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (60%uint63, 38%uint63); (43%uint63, 35%uint63); (58%uint63, 38%uint63); (58%uint63, 38%uint63); (60%uint63, 38%uint63); (13%uint63, 55%uint63); (13%uint63, 55%uint63); (52%uint63, 63%uint63); (52%uint63, 61%uint63); (52%uint63, 62%uint63); (27%uint63, 31%uint63); (28%uint63, 31%uint63); (21%uint63, 42%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 16%uint63); (14%uint63, 7%uint63); (62%uint63, 3%uint63); (20%uint63, 8%uint63); (63%uint63, 5%uint63); (12%uint63, 34%uint63); (18%uint63, 34%uint63); (22%uint63, 25%uint63); (63%uint63, 9%uint63); (24%uint63, 28%uint63); (63%uint63, 11%uint63); (20%uint63, 15%uint63); (63%uint63, 13%uint63); (56%uint63, 34%uint63); (10%uint63, 16%uint63); (24%uint63, 40%uint63); (63%uint63, 17%uint63); (20%uint63, 39%uint63); (63%uint63, 19%uint63); (20%uint63, 41%uint63); (63%uint63, 21%uint63); (20%uint63, 42%uint63); (63%uint63, 23%uint63); (18%uint63, 34%uint63); (20%uint63, 51%uint63); (20%uint63, 52%uint63); (18%uint63, 34%uint63); (63%uint63, 26%uint63); (63%uint63, 27%uint63); (20%uint63, 52%uint63); (63%uint63, 31%uint63); (63%uint63, 31%uint63); (10%uint63, 16%uint63); (14%uint63, 36%uint63); (60%uint63, 34%uint63); (14%uint63, 38%uint63); (61%uint63, 34%uint63); (56%uint63, 34%uint63); (18%uint63, 34%uint63); (56%uint63, 34%uint63); (56%uint63, 34%uint63); (61%uint63, 34%uint63); (61%uint63, 34%uint63); (61%uint63, 34%uint63); (14%uint63, 43%uint63); (61%uint63, 34%uint63); (14%uint63, 44%uint63); (14%uint63, 45%uint63); (14%uint63, 47%uint63); (56%uint63, 34%uint63); (56%uint63, 34%uint63); (61%uint63, 34%uint63); (14%uint63, 53%uint63); (14%uint63, 53%uint63); (63%uint63, 57%uint63); (24%uint63, 40%uint63); (29%uint63, 28%uint63); (30%uint63, 28%uint63); (63%uint63, 58%uint63); (63%uint63, 59%uint63); (62%uint63, 35%uint63); (62%uint63, 37%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (5%uint63, 21%uint63); (5%uint63, 22%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (20%uint63, 37%uint63); (5%uint63, 23%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 29%uint63); (39%uint63, 3%uint63); (41%uint63, 4%uint63); (47%uint63, 7%uint63); (48%uint63, 8%uint63); (49%uint63, 9%uint63); (52%uint63, 10%uint63); (53%uint63, 11%uint63); (54%uint63, 12%uint63); (54%uint63, 12%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (50%uint63, 32%uint63); (5%uint63, 45%uint63); (55%uint63, 32%uint63); (5%uint63, 46%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (41%uint63, 38%uint63); (41%uint63, 40%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 60%uint63); (5%uint63, 57%uint63); (55%uint63, 32%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (5%uint63, 62%uint63); (61%uint63, 35%uint63); (49%uint63, 56%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (5%uint63, 28%uint63); (49%uint63, 56%uint63); (41%uint63, 51%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 12%uint63); (22%uint63, 16%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (25%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (29%uint63, 37%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (4%uint63, 48%uint63); (5%uint63, 54%uint63); (6%uint63, 55%uint63); (7%uint63, 56%uint63); (3%uint63, 13%uint63); (8%uint63, 60%uint63); (9%uint63, 61%uint63); (10%uint63, 62%uint63); (11%uint63, 62%uint63); (11%uint63, 62%uint63); (22%uint63, 39%uint63); (22%uint63, 40%uint63); (22%uint63, 41%uint63); (22%uint63, 42%uint63); (22%uint63, 43%uint63); (22%uint63, 44%uint63); (22%uint63, 45%uint63); (22%uint63, 46%uint63); (22%uint63, 46%uint63); (3%uint63, 14%uint63); (3%uint63, 15%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (3%uint63, 20%uint63); (3%uint63, 21%uint63); (3%uint63, 21%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (57%uint63, 63%uint63); (47%uint63, 48%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (27%uint63, 35%uint63); (30%uint63, 38%uint63); (49%uint63, 48%uint63); (50%uint63, 48%uint63); (51%uint63, 48%uint63); (22%uint63, 41%uint63); (53%uint63, 62%uint63); (52%uint63, 56%uint63); (51%uint63, 48%uint63); (51%uint63, 48%uint63); (51%uint63, 48%uint63); (3%uint63, 59%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (29%uint63, 3%uint63); (4%uint63, 22%uint63); (30%uint63, 13%uint63); (32%uint63, 14%uint63); (33%uint63, 15%uint63); (34%uint63, 16%uint63); (35%uint63, 17%uint63); (36%uint63, 18%uint63); (37%uint63, 19%uint63); (38%uint63, 20%uint63); (38%uint63, 20%uint63); (4%uint63, 23%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (5%uint63, 51%uint63); (6%uint63, 60%uint63); (7%uint63, 61%uint63); (8%uint63, 62%uint63); (9%uint63, 62%uint63); (10%uint63, 62%uint63); (11%uint63, 62%uint63); (12%uint63, 62%uint63); (29%uint63, 39%uint63); (29%uint63, 40%uint63); (12%uint63, 62%uint63); (29%uint63, 41%uint63); (29%uint63, 42%uint63); (29%uint63, 43%uint63); (29%uint63, 44%uint63); (29%uint63, 45%uint63); (29%uint63, 46%uint63); (29%uint63, 46%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (56%uint63, 59%uint63); (56%uint63, 59%uint63); (56%uint63, 59%uint63); (56%uint63, 59%uint63); (47%uint63, 51%uint63); (56%uint63, 59%uint63); (56%uint63, 59%uint63); (56%uint63, 59%uint63); (35%uint63, 58%uint63); (29%uint63, 41%uint63); (55%uint63, 62%uint63); (4%uint63, 27%uint63); (4%uint63, 57%uint63); (48%uint63, 51%uint63); (49%uint63, 51%uint63); (50%uint63, 51%uint63); (38%uint63, 20%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (59%uint63, 29%uint63); (16%uint63, 46%uint63); (18%uint63, 51%uint63); (16%uint63, 48%uint63); (18%uint63, 60%uint63); (16%uint63, 49%uint63); (18%uint63, 60%uint63); (16%uint63, 50%uint63); (16%uint63, 50%uint63); (12%uint63, 47%uint63); (12%uint63, 53%uint63); (12%uint63, 54%uint63); (12%uint63, 55%uint63); (12%uint63, 56%uint63); (12%uint63, 57%uint63); (12%uint63, 58%uint63); (14%uint63, 52%uint63); (20%uint63, 10%uint63); (12%uint63, 61%uint63); (12%uint63, 61%uint63); (14%uint63, 62%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (17%uint63, 22%uint63); (13%uint63, 36%uint63); (17%uint63, 24%uint63); (17%uint63, 26%uint63); (17%uint63, 26%uint63); (19%uint63, 37%uint63); (15%uint63, 21%uint63); (13%uint63, 40%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (13%uint63, 45%uint63); (59%uint63, 30%uint63); (19%uint63, 37%uint63); (13%uint63, 45%uint63); (15%uint63, 23%uint63); (15%uint63, 25%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (42%uint63, 47%uint63); (43%uint63, 47%uint63); (44%uint63, 47%uint63); (45%uint63, 47%uint63); (46%uint63, 47%uint63); (48%uint63, 47%uint63); (54%uint63, 47%uint63); (56%uint63, 47%uint63); (56%uint63, 47%uint63); (56%uint63, 47%uint63); (14%uint63, 49%uint63); (13%uint63, 21%uint63); (20%uint63, 10%uint63); (18%uint63, 40%uint63); (14%uint63, 57%uint63); (14%uint63, 59%uint63); (14%uint63, 61%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (18%uint63, 55%uint63); (18%uint63, 55%uint63); (17%uint63, 24%uint63); (16%uint63, 33%uint63); (13%uint63, 25%uint63); (13%uint63, 26%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (13%uint63, 29%uint63); (19%uint63, 23%uint63); (13%uint63, 30%uint63); (42%uint63, 58%uint63); (42%uint63, 60%uint63); (42%uint63, 62%uint63); (42%uint63, 62%uint63); (42%uint63, 62%uint63); (12%uint63, 22%uint63); (42%uint63, 62%uint63); (15%uint63, 34%uint63); (17%uint63, 31%uint63); (17%uint63, 32%uint63); (17%uint63, 32%uint63); (13%uint63, 30%uint63); (42%uint63, 62%uint63); (19%uint63, 23%uint63); (42%uint63, 62%uint63); (15%uint63, 34%uint63); (12%uint63, 35%uint63); (15%uint63, 34%uint63); (12%uint63, 36%uint63); (15%uint63, 34%uint63); (12%uint63, 37%uint63); (15%uint63, 34%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (60%uint63, 25%uint63); (61%uint63, 25%uint63); (62%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (63%uint63, 25%uint63); (17%uint63, 27%uint63); (17%uint63, 38%uint63); (17%uint63, 40%uint63); (17%uint63, 40%uint63); (12%uint63, 29%uint63); (16%uint63, 21%uint63); (18%uint63, 28%uint63); (19%uint63, 51%uint63); (13%uint63, 59%uint63); (15%uint63, 26%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 47%uint63); (12%uint63, 48%uint63); (12%uint63, 49%uint63); (12%uint63, 50%uint63); (19%uint63, 51%uint63); (18%uint63, 37%uint63); (12%uint63, 52%uint63); (18%uint63, 37%uint63); (16%uint63, 22%uint63); (16%uint63, 23%uint63); (16%uint63, 24%uint63); (16%uint63, 24%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63); (20%uint63, 10%uint63); (13%uint63, 59%uint63); (12%uint63, 52%uint63); (15%uint63, 41%uint63); (15%uint63, 42%uint63); (15%uint63, 43%uint63); (15%uint63, 44%uint63); (15%uint63, 44%uint63); (14%uint63, 30%uint63); (60%uint63, 31%uint63); (60%uint63, 32%uint63); (60%uint63, 33%uint63); (60%uint63, 34%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (9%uint63, 3%uint63); (4%uint63, 30%uint63); (5%uint63, 31%uint63); (10%uint63, 32%uint63); (13%uint63, 32%uint63); (15%uint63, 40%uint63); (16%uint63, 41%uint63); (17%uint63, 42%uint63); (9%uint63, 6%uint63); (9%uint63, 7%uint63); (23%uint63, 44%uint63); (24%uint63, 45%uint63); (9%uint63, 8%uint63); (25%uint63, 46%uint63); (20%uint63, 32%uint63); (21%uint63, 32%uint63); (22%uint63, 32%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (9%uint63, 11%uint63); (9%uint63, 12%uint63); (9%uint63, 14%uint63); (26%uint63, 32%uint63); (27%uint63, 32%uint63); (28%uint63, 32%uint63); (9%uint63, 18%uint63); (9%uint63, 19%uint63); (9%uint63, 19%uint63); (28%uint63, 32%uint63); (35%uint63, 43%uint63); (36%uint63, 54%uint63); (53%uint63, 37%uint63); (53%uint63, 38%uint63); (53%uint63, 39%uint63); (10%uint63, 33%uint63); (10%uint63, 34%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (35%uint63, 43%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (53%uint63, 55%uint63); (53%uint63, 57%uint63); (53%uint63, 59%uint63); (53%uint63, 61%uint63); (53%uint63, 61%uint63); (13%uint63, 32%uint63); (35%uint63, 43%uint63); (36%uint63, 54%uint63); (53%uint63, 39%uint63); (36%uint63, 54%uint63); (53%uint63, 39%uint63); (36%uint63, 54%uint63); (53%uint63, 39%uint63); (36%uint63, 54%uint63); (53%uint63, 39%uint63); (10%uint63, 56%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (8%uint63, 21%uint63); (2%uint63, 7%uint63); (12%uint63, 21%uint63); (2%uint63, 9%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (34%uint63, 23%uint63); (36%uint63, 24%uint63); (38%uint63, 25%uint63); (40%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 61%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (20%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (53%uint63, 21%uint63); (2%uint63, 51%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 41%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (2%uint63, 41%uint63); (49%uint63, 21%uint63); (31%uint63, 21%uint63); (42%uint63, 27%uint63); (32%uint63, 21%uint63); (42%uint63, 27%uint63); (33%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (49%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 43%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (44%uint63, 21%uint63); (2%uint63, 41%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (20%uint63, 37%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (40%uint63, 3%uint63); (41%uint63, 4%uint63); (45%uint63, 5%uint63); (46%uint63, 6%uint63); (47%uint63, 7%uint63); (53%uint63, 8%uint63); (54%uint63, 9%uint63); (55%uint63, 10%uint63); (55%uint63, 10%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (48%uint63, 32%uint63); (56%uint63, 32%uint63); (11%uint63, 49%uint63); (11%uint63, 51%uint63); (56%uint63, 32%uint63); (56%uint63, 32%uint63); (56%uint63, 32%uint63); (11%uint63, 59%uint63); (11%uint63, 60%uint63); (11%uint63, 61%uint63); (11%uint63, 62%uint63); (41%uint63, 38%uint63); (57%uint63, 35%uint63); (41%uint63, 39%uint63); (56%uint63, 32%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (11%uint63, 62%uint63); (11%uint63, 28%uint63); (57%uint63, 35%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (47%uint63, 50%uint63); (41%uint63, 52%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LF0LA_0LD0RA_1RA0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0RF0RA_0RD0LA_1LA0LG_0RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LF0LA_0LD0RA_1RA0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0RF0RA_0RD0LA_1LA0LG_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LF0LA_0LD0RA_1RA1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0RF0RA_0RD0LA_1LA1LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LF0LA_0LD0RG_1RA1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0RF0RA_0RD0LG_1LA1LG_1LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RB_1RA0LC_1LA0LE_0RG---_0LG1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LB_1LA0RC_1RA0RE_0LG---_0RG1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RB_1RC0LE_1LG1RF_0RA---_0RG0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LB_1LC0RE_1RG1LF_0LA---_0LG0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RE_1LA1LC_0RG0LD_1RA0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LE_1RA1RC_0LG0RD_1LA0LB_0LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RE_1LA1LC_1RG0LD_1RA0RB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LE_1RA1RC_1LG0RD_1LA0LB_1RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LA_1LC1RA_0LC1LB_0LC0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RA_1RC1LA_0RC1RB_0RC0LG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LA_1LC1RA_0LC1LB_0LC1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RA_1RC1LA_0RC1RB_0RC1LG_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LA_1LC1RA_0LC1LB_0LF0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RA_1RC1LA_0RC1RB_0RF0LG_0RB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LA_1LC1RA_0LC1LB_0LF1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RA_1RC1LA_0RC1RB_0RF1LG_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LA_1LC1RA_0LC1LB_0LG1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RA_1RC1LA_0RC1RB_0RG1LG_1LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_1RA1LA_1RF1LG_0RD0RE_0LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD---_1LA1RA_1LF1RG_0LD0LE_0RE0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1RE1RG_1LF0RD_1LA0LF_1LA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1LE1LG_1RF0LD_1RA0RF_1RA0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB0LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB0RB_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB0RC_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB0LA_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB0RF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB0LF_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB1RB_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB1LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB1RC_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RB1LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LB1RE_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RC0LC_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LC0RC_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_0RC1LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_0LC1RE_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0RA_0LA0LD_1RF0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE0LA_0RA0RD_1LF0LA_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_25 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LC_1LB0RA_0LF0LA_1LA0LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1RC_1RB0LA_0RF0RA_1RA0RC_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_26 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1LF1LE_0LC1LD_1RB0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1RF1RE_0RC1RD_1LB0LE_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_27 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1LF1LE_0LC1LD_1RB1LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1RF1RE_0RC1RD_1LB1RF_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_28 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RA0LE_0LA0LF_1LE0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LA0RE_0RA0RF_1RE0LA_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_29 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RD0LE_0LA0LF_1LE0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LD0RE_0RA0RF_1RE0LA_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_30 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF1LE_0LC1LD_1RB1LF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LF1RE_0RC1RD_1LB1RF_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_31 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RE_0LF0LC_1RA0LF_1LA0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LE_0RF0RC_1LA0RF_1RA0RC_0LC---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_32 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1LA1LA_0LF0LC_0RB0LA_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_1RA1RA_0RF0RC_0LB0RA_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_33 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1RE0LB_1LA0LF_1LD1LA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1LE0RB_1RA0RF_1RD1RA_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_34 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LA1LC_1LF0LF_0LB0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RA1RC_1RF0RF_0RB0RD_1LB---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_35 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RD_1RE0RF_1LA0LF_0LA1RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LD_1LE0LF_1RA0RF_0RA1LG_1RC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_36 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RE_0RE1RA_1LF0RC_0LA0LF_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LE_0LE1LA_1RF0LC_0RA0RF_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_37 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0RE0RF_1LF0RC_0LA0LF_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0LE0LF_1RF0LC_0RA0RF_1RB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_38 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1LA_1LA1RF_0LA0RC_---1RG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1RA_1RA1LF_0RA0LC_---1LG_0LE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_39 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RE_1LA0RF_1LG0LD_0RA---_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1LE_1RA0LF_1RG0RD_0LA---_0RA0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_40 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RF_---0LA_1RC1LG_0RD1RE_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD0LF_---0RA_1LC1RG_0LD1LE_1RA0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_41 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RE_0LE1LB_1RF0LD_0RG---_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD0LE_0RE1RB_1LF0RD_0LG---_0LA0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_42 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0LF_1LE0RG_0RB0RF_1RE1LA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0RF_1RE0LG_0LB0LF_1LE1RA_0RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_43 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0LF_1LE1RG_0RB0RF_1RE1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0RF_1RE1LG_0LB0LF_1LE1RA_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_44 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RF_1RE1RF_1LA1LC_0LA1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0LF_1LE1LF_1RA1RC_0RA1LG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_45 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0RG_0RE---_1LF1LB_1LA0LA_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0LG_0LE---_1RF1RB_1RA0RA_0LA1LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_46 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_0RE---_1LF1LB_1LA0LA_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LG_0LE---_1RF1RB_1RA0RA_0LA1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_47 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LE_1LE0LA_1RF1LC_0RF1RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD1RE_1RE0RA_1LF1RC_0LF1LG_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_48 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RF1LE_0LC1LA_---1RG_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LF1RE_0RC1RA_---1LG_0LD0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_49 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RF1LE_0LC1LA_---1RG_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LF1RE_0RC1RA_---1LG_0LD0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_50 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RF1LE_0LC1LA_---1RG_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LF1RE_0RC1RA_---1LG_0LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_51 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RF1LE_0LC1LA_---1RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LF1RE_0RC1RA_---1LG_0LD1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_52 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1RF1LE_0LC1LA_---1LG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1LF1RE_0RC1RA_---1RG_0LD1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_53 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1RF1LE_0LC1LA_---1RG_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1LF1RE_0RC1RA_---1LG_0LD0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_54 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1RF1LE_0LC1LA_---1RG_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1LF1RE_0RC1RA_---1LG_0LD0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_55 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1RF1LE_0LC1LA_---1RG_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1LF1RE_0RC1RA_---1LG_0LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_56 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1RF1LE_0LC1LA_---1RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1LF1RE_0RC1RA_---1LG_0LD1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_57 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RE_1LA0RA_1LG0RF_0LD---_1RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LE_1RA0LA_1RG0LF_0RD---_1LG0LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_58 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RE_1LA0RG_1LF1LA_1RF0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LE_1RA0LG_1RF1RA_1LF0LD_1LB---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_59 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LA0RA_1LF1LA_1RF0RD_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LG_1RA0LA_1RF1RA_1LF0LD_1RF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_60 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LE0RC_1RF0LD_1LF0LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LG_1RE0LC_1LF0RD_1RF0RA_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_61 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LE_1LB0LA_1RF1LC_0RF0RG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RE_1RB0RA_1LF1RC_0LF0LG_---1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_62 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LE_1LB0LA_1RF1LC_0RF1RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RE_1RB0RA_1LF1RC_0LF1LG_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_63 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LE_1LE0LA_1RF1LC_0RF0RG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RE_1RE0RA_1LF1RC_0LF0LG_---1RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_64 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LE_1LE0LA_1RF1LC_0RF1RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RE_1RE0RA_1LF1RC_0LF1LG_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_65 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LA0RA_1LF1LA_1RF0RD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1LG_1RA0LA_1RF1RA_1LF0LD_0LD---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_66 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD0RA_0LF1LE_0LC0RB_1RF1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_0RD0LA_0RF1RE_0RC0LB_1LF1LG_1RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_67 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RF_1LA0RB_0LD0LF_1LB0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LF_1RA0LB_0RD0RF_1RB0LG_0RD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_68 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1LA0RD_0LF1LF_1LC1RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1RA0LD_0RF1RF_1RC1LA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_69 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RA1LD_0LC1LF_0LA0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LA1RD_0RC1RF_0RA0RA_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_70 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RA1LD_0LC1LF_0LA0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LA1RD_0RC1RF_0RA0LE_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_71 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RA1LD_0LC1LF_1RE0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LA1RD_0RC1RF_1LE0RA_0LD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_72 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0LB_1LA1RA_1LF1LC_1RG1RC_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD0RB_1RA1LA_1RF1RC_1LG1LC_---0LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_73 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD---_1LA0RE_1RF0LA_0RG0RF_1LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD---_1RA0LE_1LF0RA_0LG0LF_1RD0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_74 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD---_1RA1LA_1RF1LG_0RD0RE_0LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD---_1LA1RA_1LF1RG_0LD0LE_0RE0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_75 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD---_1RA1LA_1RF1LG_0RD0RE_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD---_1LA1RA_1LF1RG_0LD0LE_1LD0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_76 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE0LC_1LA1LD_1RC0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE0RC_1RA1RD_1LC0LG_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_77 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE0LE_1LA1LC_0RB---_0LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE0RE_1RA1RC_0LB---_0RA1RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_78 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE0LE_1LA1LC_0RB---_0LA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE0RE_1RA1RC_0LB---_0RA1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_79 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE1LF_1LA0LC_0RB0RE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE1RF_1RA0RC_0LB0LE_0RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_80 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE1LF_1LA0LC_0RB0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE1RF_1RA0RC_0LB0LE_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_81 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE1RF_1LA0LC_0RB0RE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE1LF_1RA0RC_0LB0LE_0RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_82 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1RE1RF_1LA0LC_0RB0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1LE1LF_1RA0RC_0LB0LE_1LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_83 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LG_0LE0RD_1LA0LC_1RE---_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RG_0RE0LD_1RA0RC_1LE---_1RC0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_84 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RF_1LE0RC_0LA0LD_0RB1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LF_1RE0LC_0RA0RD_0LB1LG_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_85 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_1LA0LB_0LF1LE_1LC1LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_1RA0RB_0RF1RE_1RC1RD_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_86 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1LD0RA_1LF0RB_0LB0LF_0LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1RD0LA_1RF0LB_0RB0RF_0RG0RA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_87 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1RE1LG_1LA0LF_0RD0RB_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1LE1RG_1RA0RF_0LD0LB_0LB0LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_88 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1RE1RG_1LA0LF_0RD0RB_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1LE1LG_1RA0RF_0LD0LB_0LB0LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_024_89 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RE_1LE0RB_0LF0LA_1RA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LE_1RE0LB_0RF0RA_1LA0RD_0LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_90 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RF_1RE1RF_1LA1LC_0LA1LG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LF_1LE1LF_1RA1RC_0RA1RG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_91 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RF_1RE1RF_1LA1LC_0LA1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LF_1LE1LF_1RA1RC_0RA1LG_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_92 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1RE1RD_1LA0LF_0LA0RB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LA_1LE1LD_1RA0RF_0RA0LB_1RD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_024_93 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1RE1RD_1LA0LF_0LA0RB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LA_1LE1LD_1RA0RF_0RA0LB_1LD---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_94 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RB_1RE0LE_1LA1LF_0RA0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LB_1LE0RE_1RA1RF_0LA0LB_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_95 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RB_1RE0LE_1LA1LF_0RD0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LB_1LE0RE_1RA1RF_0LD0LB_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_024_96 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RB_1RE1LF_1LA1LF_0RA0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LB_1LE1RF_1RA1RF_0LA0LB_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_97 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RB_1RE1RF_1LA1LF_0RA0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LB_1LE1LF_1RA1RF_0LA0LB_0LB---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_98 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RB_1RE1RF_1LA1LF_0RA0RB_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LB_1LE1LF_1RA1RF_0LA0LB_1RD---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_024_99 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA1LC_1LF0LF_0LB0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RA1RC_1RF0RF_0RB0RD_0RC---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
