(* FAR7_001.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 1/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (20%uint63, 29%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (11%uint63, 7%uint63); (51%uint63, 23%uint63); (53%uint63, 23%uint63); (55%uint63, 23%uint63); (11%uint63, 7%uint63); (57%uint63, 23%uint63); (59%uint63, 23%uint63); (61%uint63, 23%uint63); (61%uint63, 23%uint63); (62%uint63, 43%uint63); (63%uint63, 44%uint63); (63%uint63, 45%uint63); (63%uint63, 46%uint63); (63%uint63, 47%uint63); (63%uint63, 48%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (11%uint63, 34%uint63); (11%uint63, 52%uint63); (31%uint63, 25%uint63); (11%uint63, 54%uint63); (32%uint63, 25%uint63); (11%uint63, 56%uint63); (33%uint63, 25%uint63); (11%uint63, 58%uint63); (37%uint63, 25%uint63); (11%uint63, 60%uint63); (37%uint63, 25%uint63); (11%uint63, 60%uint63); (11%uint63, 35%uint63); (11%uint63, 36%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (52%uint63, 22%uint63); (54%uint63, 23%uint63); (56%uint63, 24%uint63); (57%uint63, 25%uint63); (58%uint63, 26%uint63); (59%uint63, 27%uint63); (61%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 31%uint63); (49%uint63, 21%uint63); (2%uint63, 33%uint63); (50%uint63, 21%uint63); (2%uint63, 35%uint63); (50%uint63, 21%uint63); (2%uint63, 35%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (30%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (32%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 60%uint63); (2%uint63, 40%uint63); (2%uint63, 37%uint63); (2%uint63, 45%uint63); (2%uint63, 38%uint63); (2%uint63, 46%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (19%uint63, 21%uint63); (2%uint63, 44%uint63); (2%uint63, 47%uint63); (2%uint63, 44%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (33%uint63, 24%uint63); (35%uint63, 25%uint63); (37%uint63, 26%uint63); (39%uint63, 27%uint63); (41%uint63, 28%uint63); (43%uint63, 29%uint63); (43%uint63, 29%uint63); (2%uint63, 47%uint63); (2%uint63, 53%uint63); (19%uint63, 21%uint63); (2%uint63, 54%uint63); (2%uint63, 44%uint63); (2%uint63, 55%uint63); (2%uint63, 46%uint63); (2%uint63, 57%uint63); (2%uint63, 48%uint63); (2%uint63, 59%uint63); (2%uint63, 50%uint63); (2%uint63, 60%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (56%uint63, 21%uint63); (2%uint63, 52%uint63); (61%uint63, 21%uint63); (34%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 32%uint63); (63%uint63, 21%uint63); (2%uint63, 32%uint63); (63%uint63, 21%uint63); (36%uint63, 21%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 58%uint63); (42%uint63, 21%uint63); (49%uint63, 21%uint63); (45%uint63, 21%uint63); (45%uint63, 21%uint63); (2%uint63, 62%uint63); (51%uint63, 21%uint63); (2%uint63, 62%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (34%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (42%uint63, 26%uint63); (44%uint63, 27%uint63); (45%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (2%uint63, 52%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (19%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 59%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (43%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (30%uint63, 21%uint63); (2%uint63, 41%uint63); (31%uint63, 21%uint63); (2%uint63, 41%uint63); (32%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (58%uint63, 22%uint63); (59%uint63, 23%uint63); (60%uint63, 24%uint63); (61%uint63, 25%uint63); (62%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 57%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (33%uint63, 21%uint63); (20%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 57%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (38%uint63, 21%uint63); (52%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 40%uint63); (59%uint63, 21%uint63); (48%uint63, 21%uint63); (54%uint63, 21%uint63); (2%uint63, 50%uint63); (60%uint63, 21%uint63); (2%uint63, 40%uint63); (60%uint63, 21%uint63); (54%uint63, 21%uint63); (39%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 24%uint63); (56%uint63, 4%uint63); (58%uint63, 5%uint63); (6%uint63, 25%uint63); (7%uint63, 26%uint63); (58%uint63, 8%uint63); (58%uint63, 10%uint63); (9%uint63, 29%uint63); (58%uint63, 12%uint63); (11%uint63, 31%uint63); (58%uint63, 14%uint63); (13%uint63, 32%uint63); (58%uint63, 16%uint63); (15%uint63, 35%uint63); (58%uint63, 18%uint63); (17%uint63, 39%uint63); (58%uint63, 19%uint63); (20%uint63, 43%uint63); (20%uint63, 43%uint63); (58%uint63, 19%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (58%uint63, 38%uint63); (21%uint63, 24%uint63); (22%uint63, 24%uint63); (23%uint63, 24%uint63); (58%uint63, 44%uint63); (58%uint63, 50%uint63); (27%uint63, 24%uint63); (58%uint63, 50%uint63); (28%uint63, 24%uint63); (30%uint63, 24%uint63); (58%uint63, 50%uint63); (58%uint63, 50%uint63); (33%uint63, 24%uint63); (40%uint63, 26%uint63); (41%uint63, 26%uint63); (42%uint63, 26%uint63); (34%uint63, 24%uint63); (58%uint63, 51%uint63); (58%uint63, 53%uint63); (58%uint63, 55%uint63); (34%uint63, 24%uint63); (49%uint63, 26%uint63); (61%uint63, 25%uint63); (63%uint63, 25%uint63); (52%uint63, 29%uint63); (54%uint63, 29%uint63); (58%uint63, 55%uint63); (57%uint63, 26%uint63); (11%uint63, 31%uint63); (58%uint63, 59%uint63); (11%uint63, 31%uint63); (58%uint63, 60%uint63); (11%uint63, 31%uint63); (56%uint63, 45%uint63); (58%uint63, 55%uint63); (56%uint63, 46%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (58%uint63, 47%uint63); (54%uint63, 29%uint63); (58%uint63, 48%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 12%uint63); (30%uint63, 13%uint63); (31%uint63, 15%uint63); (32%uint63, 17%uint63); (33%uint63, 18%uint63); (34%uint63, 21%uint63); (35%uint63, 22%uint63); (36%uint63, 23%uint63); (37%uint63, 25%uint63); (38%uint63, 28%uint63); (38%uint63, 28%uint63); (4%uint63, 39%uint63); (40%uint63, 14%uint63); (5%uint63, 44%uint63); (41%uint63, 16%uint63); (6%uint63, 45%uint63); (42%uint63, 19%uint63); (43%uint63, 20%uint63); (7%uint63, 45%uint63); (8%uint63, 45%uint63); (43%uint63, 24%uint63); (43%uint63, 26%uint63); (43%uint63, 27%uint63); (9%uint63, 45%uint63); (43%uint63, 29%uint63); (10%uint63, 45%uint63); (11%uint63, 45%uint63); (43%uint63, 29%uint63); (11%uint63, 45%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (4%uint63, 39%uint63); (51%uint63, 15%uint63); (53%uint63, 15%uint63); (59%uint63, 15%uint63); (61%uint63, 15%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (36%uint63, 23%uint63); (36%uint63, 23%uint63); (36%uint63, 23%uint63); (57%uint63, 45%uint63); (63%uint63, 45%uint63); (30%uint63, 62%uint63); (61%uint63, 15%uint63); (30%uint63, 62%uint63); (61%uint63, 15%uint63); (61%uint63, 15%uint63); (61%uint63, 15%uint63); (34%uint63, 21%uint63); (63%uint63, 45%uint63); (30%uint63, 62%uint63); (63%uint63, 45%uint63); (30%uint63, 62%uint63); (40%uint63, 14%uint63); (34%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 7%uint63); (3%uint63, 15%uint63); (3%uint63, 17%uint63); (3%uint63, 20%uint63); (10%uint63, 38%uint63); (45%uint63, 18%uint63); (11%uint63, 39%uint63); (13%uint63, 40%uint63); (3%uint63, 25%uint63); (3%uint63, 27%uint63); (19%uint63, 41%uint63); (3%uint63, 28%uint63); (22%uint63, 42%uint63); (4%uint63, 6%uint63); (24%uint63, 44%uint63); (4%uint63, 8%uint63); (51%uint63, 43%uint63); (3%uint63, 29%uint63); (4%uint63, 9%uint63); (26%uint63, 46%uint63); (3%uint63, 33%uint63); (26%uint63, 46%uint63); (3%uint63, 35%uint63); (4%uint63, 12%uint63); (3%uint63, 35%uint63); (4%uint63, 14%uint63); (4%uint63, 16%uint63); (4%uint63, 21%uint63); (53%uint63, 47%uint63); (54%uint63, 48%uint63); (55%uint63, 49%uint63); (4%uint63, 23%uint63); (56%uint63, 50%uint63); (4%uint63, 23%uint63); (57%uint63, 52%uint63); (57%uint63, 52%uint63); (45%uint63, 30%uint63); (45%uint63, 31%uint63); (45%uint63, 32%uint63); (45%uint63, 34%uint63); (45%uint63, 36%uint63); (51%uint63, 43%uint63); (45%uint63, 37%uint63); (3%uint63, 20%uint63); (45%uint63, 37%uint63); (51%uint63, 43%uint63); (51%uint63, 43%uint63); (51%uint63, 43%uint63); (51%uint63, 43%uint63); (3%uint63, 20%uint63); (51%uint63, 43%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 20%uint63); (3%uint63, 28%uint63); (24%uint63, 44%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63); (11%uint63, 39%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (32%uint63, 21%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (22%uint63, 53%uint63); (36%uint63, 44%uint63); (40%uint63, 49%uint63); (41%uint63, 50%uint63); (42%uint63, 51%uint63); (46%uint63, 54%uint63); (47%uint63, 55%uint63); (48%uint63, 57%uint63); (62%uint63, 53%uint63); (48%uint63, 57%uint63); (23%uint63, 53%uint63); (32%uint63, 31%uint63); (24%uint63, 53%uint63); (32%uint63, 33%uint63); (25%uint63, 53%uint63); (32%uint63, 35%uint63); (26%uint63, 53%uint63); (27%uint63, 53%uint63); (28%uint63, 53%uint63); (32%uint63, 37%uint63); (32%uint63, 38%uint63); (32%uint63, 39%uint63); (30%uint63, 53%uint63); (62%uint63, 53%uint63); (30%uint63, 53%uint63); (32%uint63, 43%uint63); (32%uint63, 45%uint63); (32%uint63, 45%uint63); (62%uint63, 53%uint63); (62%uint63, 53%uint63); (62%uint63, 53%uint63); (15%uint63, 61%uint63); (13%uint63, 59%uint63); (62%uint63, 53%uint63); (62%uint63, 53%uint63); (18%uint63, 8%uint63); (62%uint63, 53%uint63); (17%uint63, 56%uint63); (14%uint63, 52%uint63); (20%uint63, 10%uint63); (16%uint63, 58%uint63); (36%uint63, 44%uint63); (15%uint63, 61%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (61%uint63, 3%uint63); (61%uint63, 4%uint63); (61%uint63, 5%uint63); (61%uint63, 6%uint63); (61%uint63, 7%uint63); (61%uint63, 8%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (25%uint63, 12%uint63); (14%uint63, 47%uint63); (27%uint63, 26%uint63); (28%uint63, 40%uint63); (32%uint63, 41%uint63); (33%uint63, 42%uint63); (34%uint63, 43%uint63); (37%uint63, 44%uint63); (38%uint63, 45%uint63); (39%uint63, 46%uint63); (15%uint63, 47%uint63); (16%uint63, 47%uint63); (17%uint63, 47%uint63); (39%uint63, 46%uint63); (25%uint63, 21%uint63); (58%uint63, 53%uint63); (25%uint63, 22%uint63); (25%uint63, 23%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (20%uint63, 47%uint63); (25%uint63, 29%uint63); (25%uint63, 30%uint63); (25%uint63, 31%uint63); (24%uint63, 47%uint63); (24%uint63, 47%uint63); (25%uint63, 35%uint63); (25%uint63, 36%uint63); (25%uint63, 36%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (58%uint63, 56%uint63); (61%uint63, 52%uint63); (61%uint63, 49%uint63); (61%uint63, 50%uint63); (61%uint63, 54%uint63); (61%uint63, 10%uint63); (61%uint63, 48%uint63); (61%uint63, 60%uint63); (61%uint63, 55%uint63); (61%uint63, 51%uint63); (61%uint63, 60%uint63); (61%uint63, 49%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (61%uint63, 57%uint63); (27%uint63, 62%uint63); (59%uint63, 53%uint63); (61%uint63, 49%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_001_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LE_1LD1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RE_1RD1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_01 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LE_1LF0LD_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RE_1RF0RD_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_02 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LE_1LF1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RE_1RF1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_03 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LE_1LF1RF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RE_1RF1LF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_04 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LG_1LD1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RG_1RD1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_05 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LG_1LF1LD_1RE0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RG_1RF1RD_1LE0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_06 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE1LD_1LF1RC_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE1RD_1RF1LC_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_07 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1RE0LE_1LD1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1LE0RE_1RD1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_08 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1RE0LE_1LD1RF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1LE0RE_1RD1LF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_09 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1RE0LE_1LE1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1LE0RE_1RE1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_10 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1RE0LG_1LE1LF_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1LE0RG_1RE1RF_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_11 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RE_1RE0LF_1LD1RC_0LB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LE_1LE0RF_1RD1LC_0RB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_12 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RE_1RE0LF_1LD1RC_0RE1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LE_1LE0RF_1RD1LC_0LE1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_13 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RE_1RE0LF_1LD1RC_1RB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LE_1LE0RF_1RD1LC_1LB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_14 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RG_1RE0LF_1LD1RB_1LD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LG_1LE0RF_1RD1LB_1RD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_15 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RG_1RE0LF_1LD1RC_0RE1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LG_1LE0RF_1RD1LC_0LE1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_16 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RG_1RE0LF_1LF1RB_1LD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LG_1LE0RF_1RF1LB_1RD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_17 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_0RE0LD_1LF0LG_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_0LE0RD_1RF0RG_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_18 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_0RE0LG_1LF0LG_0LG0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_0LE0RG_1RF0RG_0RG0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_19 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_0RE0LG_1LF0LG_1RC0LB_1RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_0LE0RG_1RF0RG_1LC0RB_1LA1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_20 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD0RG_1RB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD0LG_1LB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_21 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_0LB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_0RB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_22 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_0LB1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_0RB1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_23 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_0RE1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_0LE1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_24 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_0RE1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_0LE1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_25 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1LD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1RD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_26 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1LD1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1RD1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_27 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_28 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RA1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LA1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_29 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_30 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RB1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LB1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_31 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_32 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LD1RB_1RD1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RD1LB_1LD1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_33 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF0RG_1RB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF0LG_1LB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_34 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_0LB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_0RB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_35 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_0LB1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_0RB1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_36 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1LD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1RD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_37 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1LD1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1RD1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_38 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RA1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LA1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_39 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RA1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LA1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_40 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RB1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LB1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_41 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RB1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LB1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_42 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RD1LG_0LF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LD1RG_0RF0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_43 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LD_1RE0LF_1LF1RB_1RD1LG_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RD_1LE0RF_1RF1LB_1LD1RG_1LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_44 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LE_0RE1RC_1RF0LF_1LG0LB_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RE_0LE1LC_1LF0RF_1RG0RB_1LD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_45 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LE_0RE1RG_1RF0LF_1LG0LB_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RE_0LE1LG_1LF0RF_1RG0RB_1LD0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_46 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_1LE0LB_1RF0LD_0LC1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_1RE0RB_1LF0RD_0RC1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_47 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_1LE0LB_1RF0LD_0LD1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_1RE0RB_1LF0RD_0RD1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_48 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_1LE0LB_1RF0LD_0LE1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_1RE0RB_1LF0RD_0RE1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_49 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_1LE0LB_1RF0LD_1LC1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_1RE0RB_1LF0RD_1RC1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_50 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_1LE0LB_1RF0LD_1RB1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_1RE0RB_1LF0RD_1LB1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_51 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RB_0RE1RC_1RF0LF_1LG0LB_1RD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LB_0LE1LC_1LF0RF_1RG0RB_1LD0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_52 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RB_0RE1RC_1RF0LG_1LE0LC_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LB_0LE1LC_1LF0RG_1RE0RC_1RE0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_53 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RB_0RE1RC_1RF0LG_1LE0RC_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LB_0LE1LC_1LF0RG_1RE0LC_1RE0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_54 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RB_0RE1RC_1RF0LG_1LE1RC_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LB_0LE1LC_1LF0RG_1RE1LC_1RE0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_55 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_0LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_0RC1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_56 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_0LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_0RC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_57 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_0LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_0RD1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_58 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_0LD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_0RD1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_59 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_1LC1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_1RC1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_60 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_1RC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_61 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_1RB1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_1LB1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_62 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RF_1LE0LB_1RC0LD_0RG0RD_1RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LF_1RE0RB_1LC0RD_0LG0LD_1LB1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_63 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_0RE1RC_1RF0LF_1LC0LB_0RC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_0LE1LC_1LF0RF_1RC0RB_0LC1RE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_64 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1LE0LB_1RF0LD_0LC1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1RE0RB_1LF0RD_0RC1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_65 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1LE0LB_1RF0LD_0LD1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1RE0RB_1LF0RD_0RD1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_66 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1LE0LB_1RF0LD_0LE1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1RE0RB_1LF0RD_0RE1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_67 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1LE0LB_1RF0LD_1LC1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1RE0RB_1LF0RD_1RC1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_68 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1LE0LB_1RF0LD_1RB1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1RE0RB_1LF0RD_1LB1LG_0LF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_69 : ~halts (TM_from_str "1RB---_0RC0RB_0LC1RD_1RE0LG_1LF0RG_1LD0LF_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_0RC1LD_1LE0RG_1RF0LG_1RD0RF_1LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_70 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LG_1LE0LB_0RF0LC_1LC1RA_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_0RD0RG_1RE0RB_0LF0RC_1RC1LA_1LE0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_71 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LE_1LD0LA_1LF1LE_1RB0LG_1LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RE_1RD0RA_1RF1RE_1LB0RG_1RE0LB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_72 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LE_1LD0LA_1LF1LE_1RG0LG_1LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RE_1RD0RA_1RF1RE_1LG0RG_1RE0LB") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_001_73 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_1RE0RG_1LF1RD_1RC0LF_1LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LA_1LE0LG_1RF1LD_1LC0RF_1RD0RE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_001_74 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LA_1RE0RG_1LF0RE_0LG1RE_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RA_1LE0LG_1RF0LE_0RG1LE_1LA0RF") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_75 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0LA_0RE1RA_1RF0LG_1LG0RB_1LE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LD_0RD0RA_0LE1LA_1LF0RG_1RG0LB_1RE0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_76 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1RB_1LE0LF_1RC0LD_0RG0RA_1RF1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1LB_1RE0RF_1LC0RD_0LG0LA_1LF1RD") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_77 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RA_1RE0RD_1LF0LF_0RG0LE_0LA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LA_1LE0LD_1RF0RF_0LG0RE_0RA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_001_78 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_0LE0RG_0RF0LF_0LG0LC_1RA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LE_0RE0LG_0LF0RF_0RG0RC_1LA1RC") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_79 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LE_0LE0LC_1RG0LF_1LB0RB_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1RE_0RE0RC_1LG0RF_1RB0LB_1LB0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_001_80 : ~halts (TM_from_str "1RB---_0RC0RE_1LC0RD_0LE0LD_1RA0LF_1LD1LG_1RB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LE_1RC0LD_0RE0RD_1LA0RF_1RD1RG_1LB0LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_81 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LE_1LC0RC_1LF0RA_1RG0LC_1LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RE_1RC0LC_1RF0LA_1LG0RC_1RC0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_82 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LE_1LC0RC_1LF0RA_1RG0LC_1LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RE_1RC0LC_1RF0LA_1LG0RC_1RG0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_83 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RG_1LE0LE_1RB1LF_0LE0LB_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LG_1RE0RE_1LB1RF_0RE0RB_1LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_84 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RG_1LE0LE_1RB1LF_0LE0LB_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LG_1RE0RE_1LB1RF_0RE0RB_1LC1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_85 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LG_1LE0RA_1RF0LC_0RG0RE_1LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RG_1RE0LA_1LF0RC_0LG0LE_1RC0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_86 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RG_1LE0RC_1LF0LE_0LB0LD_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LG_1RE0LC_1RF0RE_0RB0RD_1LB0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_87 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LF_1RE1LB_1RF0LC_1LE0RB_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RF_1LE1RB_1LF0RC_1RE0LB_0RC0LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_88 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LG_0LE0LA_1RF0LC_1LC0RE_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RG_0RE0RA_1LF0RC_1RC0LE_1RE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_89 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LG_0LE1RC_1RF0LC_1LC0RE_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RG_0RE1LC_1LF0RC_1RC0LE_1RE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_90 : ~halts (TM_from_str "1RB---_0RC0RG_1LC1LD_1RE0LD_1LG1RF_1RC1RE_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1RC1RD_1LE0RD_1RG1LF_1LC1LE_0LA0RG") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_91 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_0LE0LB_1LF1LD_1RG0RC_1RB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_0RE0RB_1RF1RD_1LG0LC_1LB1LF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_92 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1RE0RG_1LF1RD_1RC0LF_0LC0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1LE0LG_1RF1LD_1LC0RF_0RC0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_001_93 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_0LE1RE_1RA0LF_1LC0LC_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_0RE1LE_1LA0RF_1RC0RC_1LD0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_94 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LA_1LE0LE_1RE0LF_1LD0RA_0RC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RA_1RE0RE_1LE0RF_1RD0LA_0LC0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_95 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_0RE1RC_1RF0LE_1LC1LB_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RF_0LE1LC_1LF0RE_1RC1RB_1LC1LA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_96 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1LE1RC_1LG0LF_1LG0RA_0LB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LF_1RE1LC_1RG0RF_1RG0LA_0RB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_001_97 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RE_1LE0LD_1RF0LF_1LD0RB_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LE_1RE0RD_1LF0RF_1RD0LB_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_98 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RE_1LE0LG_1RC0LF_0LD0RF_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LE_1RE0RG_1LC0RF_0RD0LF_1LE0LA") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_001_99 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RE_1LE0LG_1RC0LF_0LD1LE_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LE_1RE0RG_1LC0RF_0RD1RE_1LE0LA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
