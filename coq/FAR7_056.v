(* FAR7_056.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 56/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (19%uint63, 8%uint63); (20%uint63, 10%uint63); (7%uint63, 45%uint63); (2%uint63, 9%uint63); (11%uint63, 51%uint63); (21%uint63, 47%uint63); (12%uint63, 52%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (22%uint63, 47%uint63); (24%uint63, 47%uint63); (25%uint63, 52%uint63); (26%uint63, 52%uint63); (27%uint63, 52%uint63); (28%uint63, 52%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (29%uint63, 52%uint63); (2%uint63, 38%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 33%uint63); (40%uint63, 47%uint63); (41%uint63, 47%uint63); (42%uint63, 47%uint63); (42%uint63, 47%uint63); (20%uint63, 15%uint63); (20%uint63, 16%uint63); (20%uint63, 17%uint63); (20%uint63, 18%uint63); (20%uint63, 23%uint63); (29%uint63, 52%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (20%uint63, 39%uint63); (20%uint63, 39%uint63); (48%uint63, 46%uint63); (54%uint63, 49%uint63); (50%uint63, 52%uint63); (2%uint63, 56%uint63); (60%uint63, 62%uint63); (2%uint63, 55%uint63); (48%uint63, 46%uint63); (48%uint63, 46%uint63); (50%uint63, 52%uint63); (2%uint63, 59%uint63); (24%uint63, 47%uint63); (21%uint63, 53%uint63); (50%uint63, 52%uint63); (50%uint63, 52%uint63); (21%uint63, 57%uint63); (2%uint63, 61%uint63); (21%uint63, 58%uint63); (60%uint63, 62%uint63); (50%uint63, 52%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (25%uint63, 9%uint63); (26%uint63, 10%uint63); (7%uint63, 34%uint63); (2%uint63, 8%uint63); (27%uint63, 47%uint63); (13%uint63, 49%uint63); (14%uint63, 51%uint63); (28%uint63, 47%uint63); (29%uint63, 47%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (35%uint63, 58%uint63); (36%uint63, 59%uint63); (37%uint63, 60%uint63); (38%uint63, 61%uint63); (39%uint63, 63%uint63); (26%uint63, 15%uint63); (26%uint63, 16%uint63); (26%uint63, 17%uint63); (26%uint63, 18%uint63); (26%uint63, 19%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (43%uint63, 47%uint63); (44%uint63, 47%uint63); (45%uint63, 47%uint63); (45%uint63, 47%uint63); (50%uint63, 46%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 33%uint63); (26%uint63, 41%uint63); (39%uint63, 63%uint63); (26%uint63, 41%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (55%uint63, 53%uint63); (48%uint63, 51%uint63); (2%uint63, 52%uint63); (50%uint63, 46%uint63); (2%uint63, 62%uint63); (50%uint63, 46%uint63); (29%uint63, 47%uint63); (56%uint63, 53%uint63); (39%uint63, 63%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (48%uint63, 51%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (27%uint63, 57%uint63); (50%uint63, 46%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 3%uint63); (4%uint63, 5%uint63); (15%uint63, 12%uint63); (10%uint63, 7%uint63); (35%uint63, 6%uint63); (29%uint63, 13%uint63); (35%uint63, 9%uint63); (18%uint63, 20%uint63); (42%uint63, 17%uint63); (25%uint63, 21%uint63); (8%uint63, 19%uint63); (56%uint63, 50%uint63); (61%uint63, 50%uint63); (58%uint63, 23%uint63); (16%uint63, 28%uint63); (38%uint63, 43%uint63); (61%uint63, 50%uint63); (32%uint63, 60%uint63); (45%uint63, 31%uint63); (35%uint63, 34%uint63); (35%uint63, 14%uint63); (58%uint63, 30%uint63); (61%uint63, 50%uint63); (58%uint63, 33%uint63); (25%uint63, 36%uint63); (38%uint63, 48%uint63); (47%uint63, 44%uint63); (45%uint63, 40%uint63); (26%uint63, 28%uint63); (61%uint63, 50%uint63); (29%uint63, 13%uint63); (25%uint63, 37%uint63); (61%uint63, 50%uint63); (42%uint63, 17%uint63); (27%uint63, 19%uint63); (35%uint63, 22%uint63); (35%uint63, 24%uint63); (54%uint63, 60%uint63); (38%uint63, 48%uint63); (29%uint63, 13%uint63); (47%uint63, 44%uint63); (39%uint63, 28%uint63); (35%uint63, 62%uint63); (35%uint63, 34%uint63); (41%uint63, 19%uint63); (58%uint63, 59%uint63); (32%uint63, 60%uint63); (35%uint63, 62%uint63); (45%uint63, 63%uint63); (56%uint63, 50%uint63); (45%uint63, 63%uint63); (38%uint63, 48%uint63); (45%uint63, 63%uint63); (25%uint63, 37%uint63); (58%uint63, 33%uint63); (16%uint63, 49%uint63); (47%uint63, 44%uint63); (52%uint63, 28%uint63); (61%uint63, 50%uint63); (35%uint63, 14%uint63); (16%uint63, 51%uint63); (42%uint63, 17%uint63); (29%uint63, 13%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (8%uint63, 3%uint63); (4%uint63, 32%uint63); (5%uint63, 35%uint63); (9%uint63, 30%uint63); (13%uint63, 31%uint63); (19%uint63, 33%uint63); (20%uint63, 34%uint63); (8%uint63, 10%uint63); (8%uint63, 11%uint63); (6%uint63, 35%uint63); (7%uint63, 35%uint63); (23%uint63, 38%uint63); (8%uint63, 14%uint63); (12%uint63, 35%uint63); (27%uint63, 39%uint63); (28%uint63, 40%uint63); (15%uint63, 35%uint63); (16%uint63, 35%uint63); (8%uint63, 17%uint63); (8%uint63, 18%uint63); (22%uint63, 35%uint63); (29%uint63, 44%uint63); (8%uint63, 21%uint63); (26%uint63, 35%uint63); (26%uint63, 35%uint63); (29%uint63, 44%uint63); (8%uint63, 24%uint63); (8%uint63, 25%uint63); (8%uint63, 25%uint63); (46%uint63, 36%uint63); (55%uint63, 37%uint63); (43%uint63, 32%uint63); (57%uint63, 41%uint63); (59%uint63, 42%uint63); (61%uint63, 32%uint63); (62%uint63, 32%uint63); (62%uint63, 32%uint63); (59%uint63, 49%uint63); (59%uint63, 50%uint63); (59%uint63, 51%uint63); (62%uint63, 32%uint63); (62%uint63, 32%uint63); (48%uint63, 30%uint63); (59%uint63, 51%uint63); (20%uint63, 63%uint63); (13%uint63, 60%uint63); (45%uint63, 35%uint63); (8%uint63, 47%uint63); (62%uint63, 32%uint63); (62%uint63, 32%uint63); (62%uint63, 32%uint63); (28%uint63, 40%uint63); (20%uint63, 63%uint63); (20%uint63, 63%uint63); (13%uint63, 60%uint63); (20%uint63, 63%uint63); (13%uint63, 60%uint63); (20%uint63, 63%uint63); (13%uint63, 60%uint63); (55%uint63, 37%uint63); (48%uint63, 30%uint63); (48%uint63, 30%uint63); (59%uint63, 42%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (12%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (28%uint63, 13%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (10%uint63, 22%uint63); (28%uint63, 13%uint63); (10%uint63, 23%uint63); (10%uint63, 41%uint63); (10%uint63, 42%uint63); (10%uint63, 43%uint63); (10%uint63, 47%uint63); (10%uint63, 47%uint63); (11%uint63, 29%uint63); (11%uint63, 30%uint63); (11%uint63, 31%uint63); (11%uint63, 32%uint63); (58%uint63, 33%uint63); (59%uint63, 34%uint63); (60%uint63, 35%uint63); (61%uint63, 36%uint63); (10%uint63, 47%uint63); (12%uint63, 24%uint63); (12%uint63, 25%uint63); (12%uint63, 26%uint63); (12%uint63, 27%uint63); (15%uint63, 37%uint63); (15%uint63, 38%uint63); (15%uint63, 39%uint63); (15%uint63, 40%uint63); (16%uint63, 48%uint63); (16%uint63, 50%uint63); (16%uint63, 52%uint63); (16%uint63, 54%uint63); (11%uint63, 32%uint63); (11%uint63, 32%uint63); (11%uint63, 32%uint63); (61%uint63, 56%uint63); (61%uint63, 57%uint63); (61%uint63, 57%uint63); (11%uint63, 32%uint63); (17%uint63, 7%uint63); (12%uint63, 44%uint63); (17%uint63, 7%uint63); (12%uint63, 45%uint63); (17%uint63, 7%uint63); (12%uint63, 46%uint63); (17%uint63, 7%uint63); (12%uint63, 46%uint63); (15%uint63, 40%uint63); (15%uint63, 40%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (10%uint63, 23%uint63); (61%uint63, 36%uint63); (61%uint63, 36%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (4%uint63, 53%uint63); (18%uint63, 10%uint63); (7%uint63, 15%uint63); (6%uint63, 54%uint63); (8%uint63, 16%uint63); (33%uint63, 12%uint63); (42%uint63, 14%uint63); (17%uint63, 34%uint63); (9%uint63, 62%uint63); (41%uint63, 39%uint63); (11%uint63, 62%uint63); (43%uint63, 40%uint63); (13%uint63, 62%uint63); (23%uint63, 54%uint63); (25%uint63, 54%uint63); (42%uint63, 38%uint63); (18%uint63, 10%uint63); (43%uint63, 44%uint63); (43%uint63, 45%uint63); (43%uint63, 46%uint63); (43%uint63, 46%uint63); (24%uint63, 16%uint63); (42%uint63, 48%uint63); (26%uint63, 16%uint63); (42%uint63, 49%uint63); (28%uint63, 16%uint63); (42%uint63, 50%uint63); (30%uint63, 16%uint63); (42%uint63, 51%uint63); (32%uint63, 16%uint63); (42%uint63, 52%uint63); (18%uint63, 10%uint63); (27%uint63, 54%uint63); (37%uint63, 16%uint63); (37%uint63, 16%uint63); (42%uint63, 52%uint63); (47%uint63, 62%uint63); (29%uint63, 54%uint63); (31%uint63, 54%uint63); (42%uint63, 38%uint63); (18%uint63, 10%uint63); (42%uint63, 38%uint63); (35%uint63, 54%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63); (43%uint63, 40%uint63); (19%uint63, 62%uint63); (20%uint63, 62%uint63); (21%uint63, 62%uint63); (22%uint63, 62%uint63); (22%uint63, 62%uint63); (55%uint63, 53%uint63); (57%uint63, 53%uint63); (59%uint63, 15%uint63); (42%uint63, 38%uint63); (60%uint63, 15%uint63); (61%uint63, 15%uint63); (33%uint63, 12%uint63); (33%uint63, 12%uint63); (33%uint63, 12%uint63); (58%uint63, 53%uint63); (56%uint63, 34%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 5%uint63); (3%uint63, 46%uint63); (7%uint63, 12%uint63); (26%uint63, 10%uint63); (6%uint63, 47%uint63); (8%uint63, 15%uint63); (37%uint63, 11%uint63); (48%uint63, 14%uint63); (24%uint63, 25%uint63); (9%uint63, 57%uint63); (13%uint63, 61%uint63); (17%uint63, 47%uint63); (44%uint63, 27%uint63); (16%uint63, 63%uint63); (18%uint63, 47%uint63); (45%uint63, 28%uint63); (29%uint63, 15%uint63); (30%uint63, 15%uint63); (31%uint63, 15%uint63); (32%uint63, 15%uint63); (33%uint63, 15%uint63); (42%uint63, 15%uint63); (42%uint63, 15%uint63); (48%uint63, 43%uint63); (19%uint63, 47%uint63); (26%uint63, 10%uint63); (20%uint63, 47%uint63); (21%uint63, 47%uint63); (48%uint63, 49%uint63); (48%uint63, 50%uint63); (48%uint63, 51%uint63); (48%uint63, 52%uint63); (48%uint63, 53%uint63); (22%uint63, 47%uint63); (23%uint63, 47%uint63); (23%uint63, 47%uint63); (26%uint63, 10%uint63); (45%uint63, 34%uint63); (45%uint63, 35%uint63); (45%uint63, 36%uint63); (45%uint63, 36%uint63); (48%uint63, 53%uint63); (60%uint63, 63%uint63); (48%uint63, 43%uint63); (48%uint63, 43%uint63); (54%uint63, 46%uint63); (55%uint63, 46%uint63); (26%uint63, 10%uint63); (38%uint63, 63%uint63); (39%uint63, 63%uint63); (40%uint63, 63%uint63); (41%uint63, 63%uint63); (41%uint63, 63%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (7%uint63, 12%uint63); (56%uint63, 46%uint63); (24%uint63, 25%uint63); (7%uint63, 12%uint63); (45%uint63, 28%uint63); (59%uint63, 46%uint63); (24%uint63, 25%uint63); (59%uint63, 46%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 27%uint63); (23%uint63, 9%uint63); (24%uint63, 10%uint63); (4%uint63, 43%uint63); (5%uint63, 44%uint63); (38%uint63, 16%uint63); (8%uint63, 45%uint63); (11%uint63, 46%uint63); (39%uint63, 17%uint63); (40%uint63, 18%uint63); (41%uint63, 19%uint63); (42%uint63, 20%uint63); (42%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (24%uint63, 26%uint63); (11%uint63, 58%uint63); (37%uint63, 27%uint63); (24%uint63, 32%uint63); (24%uint63, 33%uint63); (24%uint63, 34%uint63); (24%uint63, 35%uint63); (11%uint63, 60%uint63); (11%uint63, 62%uint63); (11%uint63, 63%uint63); (11%uint63, 63%uint63); (24%uint63, 35%uint63); (22%uint63, 47%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (48%uint63, 27%uint63); (49%uint63, 27%uint63); (50%uint63, 27%uint63); (51%uint63, 27%uint63); (25%uint63, 44%uint63); (22%uint63, 52%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (28%uint63, 44%uint63); (29%uint63, 44%uint63); (30%uint63, 44%uint63); (31%uint63, 44%uint63); (22%uint63, 57%uint63); (36%uint63, 44%uint63); (56%uint63, 27%uint63); (22%uint63, 57%uint63); (59%uint63, 27%uint63); (22%uint63, 57%uint63); (61%uint63, 27%uint63); (61%uint63, 27%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 4%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (23%uint63, 10%uint63); (2%uint63, 37%uint63); (24%uint63, 11%uint63); (3%uint63, 43%uint63); (5%uint63, 44%uint63); (26%uint63, 16%uint63); (27%uint63, 17%uint63); (8%uint63, 45%uint63); (9%uint63, 46%uint63); (28%uint63, 18%uint63); (29%uint63, 19%uint63); (34%uint63, 20%uint63); (34%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (52%uint63, 36%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (57%uint63, 38%uint63); (58%uint63, 39%uint63); (59%uint63, 40%uint63); (60%uint63, 41%uint63); (21%uint63, 6%uint63); (60%uint63, 41%uint63); (9%uint63, 61%uint63); (42%uint63, 37%uint63); (9%uint63, 61%uint63); (9%uint63, 61%uint63); (9%uint63, 61%uint63); (9%uint63, 61%uint63); (22%uint63, 47%uint63); (48%uint63, 37%uint63); (49%uint63, 37%uint63); (50%uint63, 37%uint63); (51%uint63, 37%uint63); (25%uint63, 44%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (22%uint63, 56%uint63); (21%uint63, 6%uint63); (30%uint63, 44%uint63); (31%uint63, 44%uint63); (32%uint63, 44%uint63); (33%uint63, 44%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (51%uint63, 37%uint63); (35%uint63, 44%uint63); (35%uint63, 44%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 27%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 35%uint63); (8%uint63, 36%uint63); (2%uint63, 7%uint63); (10%uint63, 37%uint63); (2%uint63, 9%uint63); (11%uint63, 38%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 61%uint63); (16%uint63, 62%uint63); (2%uint63, 15%uint63); (18%uint63, 63%uint63); (2%uint63, 17%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (47%uint63, 46%uint63); (2%uint63, 44%uint63); (55%uint63, 48%uint63); (56%uint63, 49%uint63); (57%uint63, 50%uint63); (57%uint63, 50%uint63); (22%uint63, 60%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (28%uint63, 60%uint63); (29%uint63, 60%uint63); (30%uint63, 60%uint63); (31%uint63, 60%uint63); (2%uint63, 21%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (2%uint63, 25%uint63); (2%uint63, 26%uint63); (39%uint63, 36%uint63); (2%uint63, 26%uint63); (32%uint63, 60%uint63); (2%uint63, 13%uint63); (33%uint63, 60%uint63); (34%uint63, 60%uint63); (34%uint63, 60%uint63); (40%uint63, 36%uint63); (41%uint63, 36%uint63); (42%uint63, 36%uint63); (43%uint63, 36%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (2%uint63, 13%uint63); (45%uint63, 36%uint63); (45%uint63, 36%uint63); (22%uint63, 60%uint63); (31%uint63, 60%uint63); (31%uint63, 60%uint63); (31%uint63, 60%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (22%uint63, 6%uint63); (23%uint63, 7%uint63); (2%uint63, 30%uint63); (24%uint63, 8%uint63); (25%uint63, 9%uint63); (4%uint63, 34%uint63); (5%uint63, 35%uint63); (10%uint63, 36%uint63); (11%uint63, 37%uint63); (32%uint63, 16%uint63); (42%uint63, 17%uint63); (43%uint63, 18%uint63); (44%uint63, 19%uint63); (46%uint63, 20%uint63); (46%uint63, 20%uint63); (12%uint63, 37%uint63); (13%uint63, 37%uint63); (14%uint63, 37%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (52%uint63, 53%uint63); (22%uint63, 6%uint63); (22%uint63, 6%uint63); (22%uint63, 6%uint63); (22%uint63, 6%uint63); (52%uint63, 61%uint63); (52%uint63, 62%uint63); (52%uint63, 63%uint63); (52%uint63, 63%uint63); (33%uint63, 30%uint63); (25%uint63, 21%uint63); (22%uint63, 6%uint63); (23%uint63, 51%uint63); (47%uint63, 30%uint63); (48%uint63, 30%uint63); (49%uint63, 30%uint63); (50%uint63, 30%uint63); (25%uint63, 26%uint63); (25%uint63, 27%uint63); (25%uint63, 28%uint63); (25%uint63, 29%uint63); (22%uint63, 6%uint63); (22%uint63, 6%uint63); (22%uint63, 6%uint63); (25%uint63, 29%uint63); (22%uint63, 6%uint63); (23%uint63, 57%uint63); (23%uint63, 58%uint63); (23%uint63, 59%uint63); (23%uint63, 60%uint63); (31%uint63, 35%uint63); (42%uint63, 17%uint63); (54%uint63, 30%uint63); (23%uint63, 60%uint63); (23%uint63, 60%uint63); (23%uint63, 60%uint63); (38%uint63, 35%uint63); (39%uint63, 35%uint63); (40%uint63, 35%uint63); (41%uint63, 35%uint63); (55%uint63, 30%uint63); (56%uint63, 30%uint63); (56%uint63, 30%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 57%uint63); (9%uint63, 59%uint63); (14%uint63, 59%uint63); (15%uint63, 59%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 59%uint63); (17%uint63, 59%uint63); (19%uint63, 59%uint63); (20%uint63, 59%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (20%uint63, 59%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (32%uint63, 23%uint63); (37%uint63, 24%uint63); (39%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 61%uint63); (2%uint63, 49%uint63); (2%uint63, 63%uint63); (20%uint63, 59%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 50%uint63); (2%uint63, 63%uint63); (2%uint63, 51%uint63); (2%uint63, 63%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (31%uint63, 59%uint63); (62%uint63, 59%uint63); (2%uint63, 46%uint63); (62%uint63, 59%uint63); (33%uint63, 59%uint63); (35%uint63, 59%uint63); (36%uint63, 59%uint63); (38%uint63, 59%uint63); (40%uint63, 59%uint63); (40%uint63, 59%uint63); (62%uint63, 59%uint63); (2%uint63, 48%uint63); (30%uint63, 22%uint63); (2%uint63, 55%uint63); (30%uint63, 22%uint63); (2%uint63, 55%uint63); (47%uint63, 59%uint63); (2%uint63, 34%uint63); (56%uint63, 59%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 38%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 38%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 57%uint63); (48%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (55%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (44%uint63, 21%uint63); (2%uint63, 52%uint63); (44%uint63, 21%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (47%uint63, 24%uint63); (49%uint63, 25%uint63); (51%uint63, 26%uint63); (53%uint63, 27%uint63); (55%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (4%uint63, 38%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (4%uint63, 39%uint63); (4%uint63, 40%uint63); (4%uint63, 40%uint63); (4%uint63, 30%uint63); (19%uint63, 21%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 59%uint63); (4%uint63, 33%uint63); (4%uint63, 61%uint63); (4%uint63, 34%uint63); (4%uint63, 63%uint63); (4%uint63, 35%uint63); (4%uint63, 63%uint63); (4%uint63, 36%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 36%uint63); (37%uint63, 21%uint63); (4%uint63, 45%uint63); (41%uint63, 21%uint63); (4%uint63, 45%uint63); (42%uint63, 21%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (8%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 7%uint63); (10%uint63, 21%uint63); (4%uint63, 9%uint63); (11%uint63, 21%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 21%uint63); (52%uint63, 22%uint63); (53%uint63, 23%uint63); (55%uint63, 24%uint63); (57%uint63, 25%uint63); (59%uint63, 26%uint63); (61%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (4%uint63, 33%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (45%uint63, 21%uint63); (4%uint63, 36%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (30%uint63, 21%uint63); (4%uint63, 51%uint63); (4%uint63, 51%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (19%uint63, 21%uint63); (4%uint63, 37%uint63); (4%uint63, 38%uint63); (4%uint63, 44%uint63); (4%uint63, 39%uint63); (4%uint63, 47%uint63); (4%uint63, 40%uint63); (4%uint63, 48%uint63); (4%uint63, 41%uint63); (4%uint63, 49%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 50%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 58%uint63); (7%uint63, 60%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 60%uint63); (9%uint63, 60%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 60%uint63); (13%uint63, 60%uint63); (19%uint63, 60%uint63); (20%uint63, 60%uint63); (20%uint63, 60%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (57%uint63, 22%uint63); (59%uint63, 23%uint63); (61%uint63, 24%uint63); (62%uint63, 25%uint63); (63%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (49%uint63, 60%uint63); (4%uint63, 17%uint63); (50%uint63, 60%uint63); (4%uint63, 17%uint63); (51%uint63, 60%uint63); (52%uint63, 60%uint63); (54%uint63, 60%uint63); (56%uint63, 60%uint63); (56%uint63, 60%uint63); (40%uint63, 60%uint63); (4%uint63, 48%uint63); (42%uint63, 60%uint63); (4%uint63, 53%uint63); (44%uint63, 60%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (45%uint63, 60%uint63); (45%uint63, 60%uint63); (31%uint63, 60%uint63); (4%uint63, 39%uint63); (4%uint63, 41%uint63); (4%uint63, 43%uint63); (4%uint63, 46%uint63); (33%uint63, 60%uint63); (4%uint63, 47%uint63); (33%uint63, 60%uint63); (4%uint63, 47%uint63); (4%uint63, 30%uint63); (57%uint63, 22%uint63); (4%uint63, 32%uint63); (57%uint63, 22%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 59%uint63); (7%uint63, 60%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 63%uint63); (9%uint63, 63%uint63); (14%uint63, 63%uint63); (15%uint63, 63%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 63%uint63); (20%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (58%uint63, 22%uint63); (61%uint63, 23%uint63); (62%uint63, 24%uint63); (62%uint63, 25%uint63); (62%uint63, 26%uint63); (62%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (43%uint63, 60%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (2%uint63, 49%uint63); (44%uint63, 60%uint63); (2%uint63, 51%uint63); (45%uint63, 60%uint63); (2%uint63, 52%uint63); (46%uint63, 60%uint63); (2%uint63, 52%uint63); (47%uint63, 60%uint63); (48%uint63, 60%uint63); (48%uint63, 60%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (31%uint63, 63%uint63); (20%uint63, 63%uint63); (32%uint63, 63%uint63); (32%uint63, 63%uint63); (33%uint63, 63%uint63); (35%uint63, 63%uint63); (37%uint63, 63%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (2%uint63, 30%uint63); (58%uint63, 22%uint63); (58%uint63, 22%uint63); (2%uint63, 34%uint63); (2%uint63, 36%uint63); (58%uint63, 22%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (58%uint63, 21%uint63); (2%uint63, 17%uint63); (60%uint63, 21%uint63); (2%uint63, 17%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 38%uint63); (41%uint63, 21%uint63); (2%uint63, 40%uint63); (41%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 52%uint63); (2%uint63, 43%uint63); (2%uint63, 54%uint63); (2%uint63, 44%uint63); (2%uint63, 56%uint63); (2%uint63, 44%uint63)].
Local Definition dfa_21 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 39%uint63); (54%uint63, 21%uint63); (2%uint63, 41%uint63); (56%uint63, 21%uint63); (2%uint63, 43%uint63); (56%uint63, 21%uint63); (2%uint63, 43%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (19%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (45%uint63, 21%uint63); (38%uint63, 21%uint63); (2%uint63, 48%uint63); (40%uint63, 21%uint63); (2%uint63, 48%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_22 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (47%uint63, 24%uint63); (49%uint63, 25%uint63); (51%uint63, 26%uint63); (53%uint63, 27%uint63); (55%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (59%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 31%uint63); (2%uint63, 39%uint63); (2%uint63, 32%uint63); (2%uint63, 40%uint63); (2%uint63, 33%uint63); (2%uint63, 41%uint63); (2%uint63, 34%uint63); (2%uint63, 42%uint63); (2%uint63, 35%uint63); (2%uint63, 43%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 43%uint63); (19%uint63, 21%uint63); (2%uint63, 60%uint63); (37%uint63, 21%uint63); (38%uint63, 21%uint63); (38%uint63, 21%uint63); (2%uint63, 61%uint63)].
Local Definition dfa_23 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 7%uint63); (4%uint63, 14%uint63); (5%uint63, 11%uint63); (9%uint63, 52%uint63); (6%uint63, 24%uint63); (8%uint63, 18%uint63); (12%uint63, 29%uint63); (13%uint63, 52%uint63); (9%uint63, 53%uint63); (16%uint63, 20%uint63); (15%uint63, 28%uint63); (10%uint63, 24%uint63); (9%uint63, 54%uint63); (21%uint63, 29%uint63); (23%uint63, 43%uint63); (17%uint63, 52%uint63); (9%uint63, 54%uint63); (22%uint63, 29%uint63); (37%uint63, 40%uint63); (27%uint63, 29%uint63); (30%uint63, 24%uint63); (31%uint63, 24%uint63); (32%uint63, 18%uint63); (38%uint63, 34%uint63); (39%uint63, 58%uint63); (9%uint63, 54%uint63); (33%uint63, 24%uint63); (25%uint63, 28%uint63); (51%uint63, 46%uint63); (16%uint63, 20%uint63); (16%uint63, 20%uint63); (55%uint63, 52%uint63); (16%uint63, 20%uint63); (63%uint63, 50%uint63); (16%uint63, 20%uint63); (35%uint63, 24%uint63); (26%uint63, 52%uint63); (19%uint63, 24%uint63); (44%uint63, 18%uint63); (36%uint63, 29%uint63); (39%uint63, 59%uint63); (62%uint63, 40%uint63); (38%uint63, 49%uint63); (55%uint63, 52%uint63); (39%uint63, 59%uint63); (25%uint63, 28%uint63); (39%uint63, 59%uint63); (9%uint63, 54%uint63); (63%uint63, 50%uint63); (25%uint63, 28%uint63); (23%uint63, 43%uint63); (21%uint63, 29%uint63); (21%uint63, 29%uint63); (21%uint63, 29%uint63); (9%uint63, 54%uint63); (63%uint63, 50%uint63); (63%uint63, 50%uint63); (38%uint63, 56%uint63); (38%uint63, 57%uint63); (63%uint63, 50%uint63); (63%uint63, 50%uint63); (48%uint63, 52%uint63); (23%uint63, 43%uint63)].
Local Definition dfa_24 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (8%uint63, 4%uint63); (3%uint63, 10%uint63); (15%uint63, 5%uint63); (7%uint63, 13%uint63); (9%uint63, 24%uint63); (19%uint63, 12%uint63); (15%uint63, 18%uint63); (41%uint63, 32%uint63); (15%uint63, 20%uint63); (6%uint63, 10%uint63); (22%uint63, 17%uint63); (14%uint63, 63%uint63); (11%uint63, 10%uint63); (15%uint63, 23%uint63); (42%uint63, 43%uint63); (27%uint63, 26%uint63); (21%uint63, 63%uint63); (57%uint63, 30%uint63); (44%uint63, 43%uint63); (60%uint63, 33%uint63); (15%uint63, 25%uint63); (47%uint63, 43%uint63); (60%uint63, 35%uint63); (16%uint63, 10%uint63); (60%uint63, 37%uint63); (29%uint63, 63%uint63); (47%uint63, 43%uint63); (60%uint63, 37%uint63); (15%uint63, 28%uint63); (31%uint63, 10%uint63); (40%uint63, 26%uint63); (7%uint63, 56%uint63); (34%uint63, 10%uint63); (45%uint63, 26%uint63); (36%uint63, 10%uint63); (48%uint63, 26%uint63); (39%uint63, 10%uint63); (22%uint63, 62%uint63); (53%uint63, 26%uint63); (47%uint63, 43%uint63); (41%uint63, 32%uint63); (41%uint63, 32%uint63); (7%uint63, 56%uint63); (41%uint63, 32%uint63); (47%uint63, 43%uint63); (27%uint63, 55%uint63); (41%uint63, 32%uint63); (47%uint63, 43%uint63); (14%uint63, 63%uint63); (27%uint63, 61%uint63); (14%uint63, 63%uint63); (60%uint63, 37%uint63); (47%uint63, 43%uint63); (22%uint63, 62%uint63); (29%uint63, 63%uint63); (38%uint63, 10%uint63); (15%uint63, 20%uint63); (15%uint63, 25%uint63); (60%uint63, 37%uint63); (15%uint63, 20%uint63); (29%uint63, 63%uint63); (58%uint63, 63%uint63); (46%uint63, 10%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_056_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD0LF_1LE0LA_1LA0RG_1RD1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD0RF_1RE0RA_1RA0LG_1LD1RF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF1LA_1RF1LF_1RG0RB_0LA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_1RF1RA_1LF1RF_1LG0LB_0RA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_0LA0LC_1RF0RG_---0RD_1RC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_0RA0RC_1LF0LG_---0LD_1LC1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_0LA0LC_1RF0RG_---0RD_1RC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_0RA0RC_1LF0LG_---0LD_1LC1RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_0LA0LC_1RF0RG_---0RD_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_0RA0RC_1LF0LG_---0LD_1LC1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_1LB1LA_1RA0LE_---0RG_0RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LF_1RB1RA_1LA0RE_---0LG_0LC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0LC_0RG1LE_1LA1LC_---0LG_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0RC_0LG1RE_1RA1RC_---0RG_1LA0LD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0RB_1LC0LE_0LF0LC_1RC0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0LB_1RC0RE_0RF0RC_1LC0LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RB_1LE0LD_0LA0RG_1LE---_0LA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LB_1RE0RD_0RA0LG_1RE---_0RA1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RA_0LE0LA_1LB0LC_1RD0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD0LA_0RE0RA_1RB0RC_1LD0LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RE_1LC0LD_1RF0RB_0RD0RD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LE_1RC0RD_1LF0LB_0LD0LD_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0LA_1RB0RE_1RD1LF_0LE0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD0RA_1LB0LE_1LD1RF_0RE0RD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0RF_1LE0LF_0LA0LD_0LA0RB_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0LF_1RE0RF_0RA0RD_0RA0LB_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_13 : ~halts (TM_from_str "1RB1LE_0LB1RC_1LD0RG_---0RE_1LF0LF_1LA0RA_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RB1LC_1RD0LG_---0LE_1RF0RF_1RA0LA_0LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_14 : ~halts (TM_from_str "1RB1LE_0LB1RC_1LD0RG_---0RE_1LF0LF_1LA0RA_1RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RB1LC_1RD0LG_---0LE_1RF0RF_1RA0LA_1LD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_15 : ~halts (TM_from_str "1RB1LE_0LC---_1LE1LD_1LC0RF_1RD0LC_0RA0RG_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC---_1RE1RD_1RC0LF_1LD0RC_0LA0LG_1LD0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_16 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LC0LE_1RF0RC_1RG0RB_1LE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RC0RE_1LF0LC_1LG0LB_1RE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_17 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RE1RD_1LE---_0RG0LF_0LB1LG_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC0LC_1LE1LD_1RE---_0LG0RF_0RB1RG_1LA0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_18 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0LD_1RE1LB_1RC1RF_0RA0RG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0RD_1LE1RB_1LC1LF_0LA0LG_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_19 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE0RD_1RE1LG_1LA0LC_---1RG_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE0LD_1LE1RG_1RA0RC_---1LG_1LF0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_20 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RC0LD_1LB1RE_1RD0LE_---1RG_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LC0RD_1RB1LE_1LD0RE_---1LG_0LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RE0LD_1LB1RE_1RD0LE_---1RG_0RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LE0RD_1RB1LE_1LD0RE_---1LG_0LD1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_22 : ~halts (TM_from_str "1RB1LE_0LC1RA_0RA1RD_0RE---_1RF0LF_1LB0LG_1RC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC1LA_0LA1LD_0LE---_1LF0RF_1RB0RG_1LC0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_23 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1RC_0LA0RG_1LD1LA_---0LE_1RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1LC_0RA0LG_1RD1RA_---0RE_1LA1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_24 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RB_0LF0LA_0LG0LD_1RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LG_1RE1LB_0RF0RA_0RG0RD_1LD1LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_25 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_1RA0LE_0RB1LF_0LG0LC_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_1LA0RE_0LB1RF_0RG0RC_0RD0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_26 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_1LE0RD_0LA1LD_0RA0RG_0LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_1RE0LD_0RA1RD_0LA0LG_0RA0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_27 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_1LE0RD_0LA1LD_0RA1RG_0RC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_1RE0LD_0RA1RD_0LA1LG_0LC0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_28 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_1LE0RD_0LA1LD_0RA1RG_0RC0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_1RE0LD_0RA1RD_0LA1LG_0LC0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_29 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA1LC_0LF0RD_0RD0LE_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0RA1RC_0RF0LD_0LD0RE_1LA1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_30 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LA_0RE1LF_0LG0RF_1RC0RG_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RA_0LE1RF_0RG0LF_1LC0LG_0RA0RD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_31 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA1RG_0RF0LC_1RC0LA_1RB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1RA1LG_0LF0RC_1LC0RA_1LB0LC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_32 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA1RG_1LC0LA_0LC0RG_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1RA1LG_1RC0RA_0RC0LG_1LA0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_33 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1RE0RG_1LC0LC_1RB0LA_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1LE0LG_1RC0RC_1LB0RA_0RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_34 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1RE0RG_1LC0LC_1RB0LA_0LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RF_1LE0LG_1RC0RC_1LB0RA_0RC0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_35 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_0LA0LD_1LF0RG_1LD0LA_1RD1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_0RA0RD_1RF0LG_1RD0RA_1LD1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_36 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_1LD1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_1RD1LA_0RG0RF_0RE0LB_1RC1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_37 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_1LE0LD_1RF1LF_1LC0RG_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_1RE0RD_1LF1RF_1RC0LG_0LE0LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_38 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_1LE0LD_1RF1LF_1LC0RG_1LB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_1RE0RD_1LF1RF_1RC0LG_1RB0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_39 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_1LE1RA_0LG0LF_0LE0RB_1LC1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_1RE1LA_0RG0RF_0RE0LB_1RC1LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_40 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_1RE1LE_1LF0LG_0LA0LE_1RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LG_1LE1RE_1RF0RG_0RA0RE_1LF0LB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_41 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RE_0LA1RG_0LF0RD_0LB0RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1LE_0RA1LG_0RF0LD_0RB0LA_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_42 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LA_1LA0RF_0LA0LD_0RG1RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0RA_1RA0LF_0RA0RD_0LG1LA_---0RA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_43 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LA_1LA0RF_0LA0LD_0RG1RA_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0RA_1RA0LF_0RA0RD_0LG1LA_---1RB") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_44 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0LA_1LA0RF_0LA0LD_1RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0RA_1RA0LF_0RA0RD_1LG1LA_---0LC") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_45 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LF_1LA0RF_0LA0LD_0RG1RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD1RF_1RA0LF_0RA0RD_0LG1LA_---0RA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_46 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LF_1LA0RF_0LA0LD_1RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD1RF_1RA0LF_0RA0RD_1LG1LA_---0LC") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_47 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1RF_1LE0RB_0LA1LD_0RG1RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD1LF_1RE0LB_0RA1RD_0LG1LA_---1LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_48 : ~halts (TM_from_str "1RB1LE_0RC0LE_0LD1LD_1LE1RG_1RF1LB_0RG0RA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RE_0RD1RD_1RE1LG_1LF1RB_0LG0LA_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_49 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RA_1LE1RF_0LA1LF_0RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LA_1RE1LF_0RA1RF_0LG0RC_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_50 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RD_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LD_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_51 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD0LF_---0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_52 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0LF_0LA0LB_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0RF_0RA0RB_0RE1LG_0LF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_53 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0LF_0LA0LB_0RG1RF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0RF_0RA0RB_0LG1LF_0RE---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_54 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_0LF1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LF_0RA0RB_0RF1LG_0RA---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_55 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_0LG---_0LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LF_0RA0RB_0RG---_0RG1LE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_56 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_1LG---_0RG0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LF_0RA0RB_1RG---_0LG0RE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_57 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_1RF1LG_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LF_0RA0RB_1LF1RG_---0RE") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_58 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA1RF_0LE1LG_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LF_0RA1LF_0RE1RG_---0RB") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_59 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_0LA0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_0RA0LA_0RE---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_60 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_0LA0RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_0RA0LA_0RF---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_61 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_0LA0RA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_0RA0LA_1LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_62 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_0LE0RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_0RE0LA_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_63 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_0RG0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_0LG0LA_0RE---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_64 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0LF_1LC0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0RF_1RC0LA_0RE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_65 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0RF_0LB1LF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0LF_0RB1RF_0RE---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_66 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0LA0RF_1RB1LG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0RA0LF_1LB1RG_0RE---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_67 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RG_0RF0LB_0LA1LF_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC0LG_0LF0RB_0RA1RF_0RF---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_056_68 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC1LF_0LA0LB_0LE1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RB1LD_1LC1RF_0RA0RB_0RE1LG_---0LF") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_69 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RG_0LE0LB_1RA1RF_1LC0RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LG_0RE0RB_1LA1LF_1RC0LE_---0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_70 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LF_1LA0RG_0LA0LB_1RA---_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0RF_1RA0LG_0RA0RB_1LA---_0RE---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_71 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LF_1LA0RG_0LF0LB_1RA1LE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0RF_1RA0LG_0RF0RB_1LA1RE_0RE---") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_72 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_1LA0LA_0LA0LB_0LF1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_1RA0RA_0RA0RB_0RF1LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_73 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1LF_1LA0RG_0LA0LB_1RF1RB_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1RF_1RA0LG_0RA0RB_1LF1LB_0RE---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_74 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RE_1LA0RG_1LF0RB_0LA0LF_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LE_1RA0LG_1RF0LB_0RA0RF_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_75 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_0LF1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_0RF1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_76 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC0LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_77 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC0LG_0RE---") dfa_22 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_78 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC0RG_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC0LG_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_79 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC0LG_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_80 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_81 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_82 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_83 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_84 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_85 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_86 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1RF_1LA0LA_0LA0LB_1RC1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD1LF_1RA0RA_0RA0RB_1LC1LG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_87 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_1LE---_1LA0LF_1LG0RE_1LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LF_1RE---_1RA0RF_1RG0LE_1RA0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_88 : ~halts (TM_from_str "1RB1LE_0RC0RD_0LD1LF_1LE0RA_0LA1LC_1RG1RD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_0RD1RF_1RE0LA_0RA1RC_1LG1LD_---0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_89 : ~halts (TM_from_str "1RB1LE_0RC0RD_0RD---_0LE1LF_1RF0LG_1RG0LD_1LF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_0LD---_0RE1RF_1LF0RG_1LG0RD_1RF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_90 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RF_1LC1RE_1LC0LE_---1RG_0RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LF_1RC1LE_1RC0RE_---1LG_0LC1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_91 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LC1LA_0RG1RA_1LA0LF_0LE0RA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RC1RA_0LG1LA_1RA0RF_0RE0LA_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_92 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RA_0LE0LD_1RF0LC_1RA0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LA_0RE0RD_1LF0RC_1LA0LG_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_93 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RA_0LE0LD_1RF0LC_1RA1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LA_0RE0RD_1LF0RC_1LA1LG_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_94 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_0LA0LG_1LC1RD_---0RG_1LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LF_0RA0RG_1RC1LD_---0LG_1RA0LE") dfa_23 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_95 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RG_0LE0LD_1RF0LC_1RA---_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LG_0RE0RD_1LF0RC_1LA---_1LB1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_056_96 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LF_0LE1RG_1RA1RF_1LC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0RF_0RE1LG_1LA1LF_1RC1RB_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_056_97 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0LC_1RE0RA_1LA0LC_---0RG_0RD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0RC_1LE0LA_1RA0RC_---0LG_0LD1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_056_98 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RC_1LA0RB_0LA0LB_1RG---_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD0LC_1RA0LB_0RA0RB_1LG---_1LD0LE") dfa_24 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_056_99 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RA_1LA0LD_1LC0LF_0RG0RA_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LA_1RA0RD_1RC0RF_0LG0LA_1RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
