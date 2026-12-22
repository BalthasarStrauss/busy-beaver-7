(* FAR7_009.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 9/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 24%uint63); (7%uint63, 26%uint63); (8%uint63, 5%uint63); (10%uint63, 28%uint63); (58%uint63, 54%uint63); (9%uint63, 23%uint63); (59%uint63, 55%uint63); (60%uint63, 56%uint63); (12%uint63, 25%uint63); (15%uint63, 29%uint63); (63%uint63, 57%uint63); (16%uint63, 31%uint63); (18%uint63, 34%uint63); (63%uint63, 61%uint63); (63%uint63, 62%uint63); (20%uint63, 38%uint63); (63%uint63, 62%uint63); (22%uint63, 44%uint63); (63%uint63, 62%uint63); (22%uint63, 44%uint63); (63%uint63, 62%uint63); (10%uint63, 30%uint63); (27%uint63, 24%uint63); (10%uint63, 35%uint63); (33%uint63, 24%uint63); (8%uint63, 32%uint63); (37%uint63, 24%uint63); (10%uint63, 39%uint63); (42%uint63, 24%uint63); (10%uint63, 40%uint63); (11%uint63, 28%uint63); (8%uint63, 36%uint63); (10%uint63, 43%uint63); (46%uint63, 24%uint63); (13%uint63, 28%uint63); (8%uint63, 41%uint63); (10%uint63, 48%uint63); (49%uint63, 24%uint63); (50%uint63, 24%uint63); (14%uint63, 28%uint63); (8%uint63, 45%uint63); (53%uint63, 24%uint63); (10%uint63, 48%uint63); (17%uint63, 28%uint63); (8%uint63, 47%uint63); (19%uint63, 28%uint63); (53%uint63, 24%uint63); (8%uint63, 51%uint63); (8%uint63, 52%uint63); (21%uint63, 28%uint63); (21%uint63, 28%uint63); (8%uint63, 52%uint63); (7%uint63, 26%uint63); (7%uint63, 26%uint63); (7%uint63, 26%uint63); (7%uint63, 26%uint63); (58%uint63, 54%uint63); (58%uint63, 54%uint63); (58%uint63, 54%uint63); (7%uint63, 26%uint63); (7%uint63, 26%uint63); (58%uint63, 54%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (59%uint63, 21%uint63); (59%uint63, 21%uint63); (17%uint63, 21%uint63); (19%uint63, 21%uint63); (17%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 48%uint63); (2%uint63, 58%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (49%uint63, 21%uint63); (2%uint63, 63%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (19%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (2%uint63, 48%uint63); (2%uint63, 15%uint63); (2%uint63, 48%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (2%uint63, 15%uint63); (31%uint63, 23%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 46%uint63); (19%uint63, 21%uint63); (2%uint63, 46%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (62%uint63, 21%uint63); (2%uint63, 57%uint63); (63%uint63, 21%uint63); (2%uint63, 59%uint63); (63%uint63, 21%uint63); (2%uint63, 61%uint63); (63%uint63, 21%uint63); (2%uint63, 61%uint63); (63%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 48%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 61%uint63); (19%uint63, 21%uint63); (44%uint63, 21%uint63); (52%uint63, 21%uint63); (52%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 38%uint63); (2%uint63, 51%uint63); (2%uint63, 54%uint63); (2%uint63, 56%uint63); (43%uint63, 21%uint63); (2%uint63, 58%uint63); (45%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 58%uint63); (63%uint63, 21%uint63); (46%uint63, 21%uint63); (63%uint63, 21%uint63); (47%uint63, 21%uint63); (63%uint63, 21%uint63); (49%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (4%uint63, 21%uint63); (5%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (53%uint63, 22%uint63); (54%uint63, 23%uint63); (55%uint63, 24%uint63); (56%uint63, 25%uint63); (57%uint63, 26%uint63); (58%uint63, 27%uint63); (59%uint63, 28%uint63); (60%uint63, 29%uint63); (60%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 45%uint63); (19%uint63, 21%uint63); (2%uint63, 34%uint63); (2%uint63, 34%uint63); (2%uint63, 61%uint63); (35%uint63, 21%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (36%uint63, 21%uint63); (36%uint63, 21%uint63); (37%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (43%uint63, 21%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 21%uint63); (2%uint63, 3%uint63); (6%uint63, 22%uint63); (2%uint63, 5%uint63); (8%uint63, 23%uint63); (2%uint63, 7%uint63); (10%uint63, 30%uint63); (2%uint63, 9%uint63); (12%uint63, 31%uint63); (2%uint63, 11%uint63); (14%uint63, 36%uint63); (2%uint63, 13%uint63); (16%uint63, 37%uint63); (2%uint63, 15%uint63); (18%uint63, 39%uint63); (2%uint63, 17%uint63); (20%uint63, 44%uint63); (2%uint63, 19%uint63); (20%uint63, 44%uint63); (2%uint63, 19%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (24%uint63, 23%uint63); (25%uint63, 23%uint63); (26%uint63, 23%uint63); (53%uint63, 21%uint63); (56%uint63, 21%uint63); (42%uint63, 23%uint63); (43%uint63, 23%uint63); (46%uint63, 23%uint63); (46%uint63, 23%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (45%uint63, 37%uint63); (63%uint63, 21%uint63); (47%uint63, 37%uint63); (47%uint63, 37%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (63%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 62%uint63); (2%uint63, 48%uint63); (20%uint63, 44%uint63); (2%uint63, 27%uint63); (2%uint63, 28%uint63); (2%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 32%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 33%uint63); (2%uint63, 41%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (52%uint63, 31%uint63); (54%uint63, 31%uint63); (55%uint63, 31%uint63); (2%uint63, 35%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 39%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 38%uint63); (52%uint63, 21%uint63); (53%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (41%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (50%uint63, 42%uint63); (52%uint63, 23%uint63); (11%uint63, 7%uint63); (54%uint63, 23%uint63); (11%uint63, 7%uint63); (56%uint63, 23%uint63); (11%uint63, 7%uint63); (58%uint63, 23%uint63); (11%uint63, 7%uint63); (58%uint63, 23%uint63); (58%uint63, 23%uint63); (58%uint63, 23%uint63); (20%uint63, 29%uint63); (53%uint63, 43%uint63); (55%uint63, 44%uint63); (57%uint63, 45%uint63); (59%uint63, 46%uint63); (61%uint63, 47%uint63); (63%uint63, 48%uint63); (63%uint63, 49%uint63); (63%uint63, 49%uint63); (11%uint63, 30%uint63); (31%uint63, 25%uint63); (11%uint63, 51%uint63); (11%uint63, 32%uint63); (11%uint63, 60%uint63); (11%uint63, 34%uint63); (11%uint63, 62%uint63); (11%uint63, 36%uint63); (11%uint63, 62%uint63); (11%uint63, 38%uint63); (33%uint63, 25%uint63); (11%uint63, 39%uint63); (35%uint63, 25%uint63); (11%uint63, 40%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (33%uint63, 22%uint63); (35%uint63, 23%uint63); (37%uint63, 24%uint63); (39%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (45%uint63, 29%uint63); (45%uint63, 29%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 38%uint63); (2%uint63, 53%uint63); (2%uint63, 40%uint63); (2%uint63, 54%uint63); (2%uint63, 46%uint63); (55%uint63, 21%uint63); (2%uint63, 47%uint63); (56%uint63, 21%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 54%uint63); (2%uint63, 50%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (19%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (31%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 61%uint63); (34%uint63, 21%uint63); (2%uint63, 63%uint63); (36%uint63, 21%uint63); (2%uint63, 63%uint63); (44%uint63, 21%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 43%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 51%uint63); (55%uint63, 21%uint63); (19%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 53%uint63); (57%uint63, 21%uint63); (2%uint63, 54%uint63); (62%uint63, 21%uint63); (2%uint63, 54%uint63); (62%uint63, 21%uint63); (2%uint63, 40%uint63); (62%uint63, 21%uint63); (2%uint63, 40%uint63); (48%uint63, 21%uint63); (62%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (38%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63); (2%uint63, 61%uint63); (46%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 21%uint63); (44%uint63, 22%uint63); (48%uint63, 23%uint63); (50%uint63, 24%uint63); (52%uint63, 25%uint63); (54%uint63, 26%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (58%uint63, 29%uint63); (58%uint63, 29%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (45%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (53%uint63, 21%uint63); (53%uint63, 21%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63); (4%uint63, 38%uint63); (4%uint63, 36%uint63); (4%uint63, 39%uint63); (4%uint63, 37%uint63); (4%uint63, 40%uint63); (4%uint63, 37%uint63); (4%uint63, 41%uint63); (19%uint63, 21%uint63); (4%uint63, 42%uint63); (4%uint63, 43%uint63); (4%uint63, 43%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (31%uint63, 21%uint63); (4%uint63, 59%uint63); (4%uint63, 60%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (60%uint63, 30%uint63); (63%uint63, 31%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 37%uint63); (46%uint63, 25%uint63); (49%uint63, 25%uint63); (50%uint63, 25%uint63); (51%uint63, 25%uint63); (51%uint63, 25%uint63); (11%uint63, 59%uint63); (11%uint63, 59%uint63); (43%uint63, 27%uint63); (11%uint63, 45%uint63); (44%uint63, 27%uint63); (44%uint63, 27%uint63); (11%uint63, 47%uint63); (11%uint63, 48%uint63); (11%uint63, 48%uint63); (61%uint63, 23%uint63); (62%uint63, 23%uint63); (62%uint63, 23%uint63); (62%uint63, 23%uint63); (62%uint63, 23%uint63); (62%uint63, 23%uint63); (62%uint63, 23%uint63); (20%uint63, 29%uint63); (11%uint63, 52%uint63); (11%uint63, 38%uint63); (11%uint63, 39%uint63); (11%uint63, 53%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (11%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (14%uint63, 21%uint63); (2%uint63, 10%uint63); (15%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 50%uint63); (2%uint63, 52%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (53%uint63, 21%uint63); (56%uint63, 21%uint63); (56%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 40%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (44%uint63, 21%uint63); (60%uint63, 21%uint63); (19%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 51%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 51%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (18%uint63, 3%uint63); (19%uint63, 45%uint63); (48%uint63, 8%uint63); (49%uint63, 9%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (18%uint63, 12%uint63); (18%uint63, 13%uint63); (50%uint63, 14%uint63); (51%uint63, 15%uint63); (26%uint63, 45%uint63); (27%uint63, 45%uint63); (18%uint63, 16%uint63); (18%uint63, 17%uint63); (28%uint63, 45%uint63); (29%uint63, 45%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (51%uint63, 22%uint63); (51%uint63, 23%uint63); (18%uint63, 32%uint63); (18%uint63, 33%uint63); (51%uint63, 30%uint63); (51%uint63, 31%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (18%uint63, 37%uint63); (18%uint63, 37%uint63); (34%uint63, 45%uint63); (36%uint63, 45%uint63); (6%uint63, 35%uint63); (51%uint63, 31%uint63); (6%uint63, 35%uint63); (36%uint63, 45%uint63); (29%uint63, 45%uint63); (29%uint63, 45%uint63); (29%uint63, 45%uint63); (18%uint63, 38%uint63); (52%uint63, 41%uint63); (18%uint63, 39%uint63); (53%uint63, 43%uint63); (60%uint63, 59%uint63); (18%uint63, 40%uint63); (18%uint63, 40%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (57%uint63, 43%uint63); (58%uint63, 43%uint63); (58%uint63, 43%uint63); (6%uint63, 5%uint63); (6%uint63, 5%uint63); (61%uint63, 62%uint63); (6%uint63, 42%uint63); (6%uint63, 44%uint63); (61%uint63, 62%uint63); (53%uint63, 46%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (10%uint63, 18%uint63); (10%uint63, 19%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (22%uint63, 38%uint63); (23%uint63, 38%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (10%uint63, 34%uint63); (10%uint63, 34%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (5%uint63, 29%uint63); (4%uint63, 35%uint63); (4%uint63, 35%uint63); (47%uint63, 39%uint63); (49%uint63, 40%uint63); (49%uint63, 51%uint63); (5%uint63, 48%uint63); (5%uint63, 50%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (43%uint63, 38%uint63); (44%uint63, 38%uint63); (4%uint63, 41%uint63); (10%uint63, 45%uint63); (4%uint63, 42%uint63); (10%uint63, 46%uint63); (49%uint63, 51%uint63); (44%uint63, 38%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (10%uint63, 17%uint63); (5%uint63, 50%uint63); (5%uint63, 50%uint63); (5%uint63, 50%uint63); (5%uint63, 53%uint63); (49%uint63, 40%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (10%uint63, 38%uint63); (11%uint63, 38%uint63); (12%uint63, 38%uint63); (13%uint63, 38%uint63); (6%uint63, 35%uint63); (6%uint63, 36%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (5%uint63, 27%uint63); (4%uint63, 32%uint63); (4%uint63, 32%uint63); (33%uint63, 38%uint63); (34%uint63, 38%uint63); (34%uint63, 38%uint63); (7%uint63, 39%uint63); (7%uint63, 58%uint63); (7%uint63, 58%uint63); (7%uint63, 58%uint63); (7%uint63, 58%uint63); (7%uint63, 58%uint63); (7%uint63, 58%uint63); (4%uint63, 31%uint63); (4%uint63, 31%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (6%uint63, 21%uint63); (5%uint63, 63%uint63); (45%uint63, 38%uint63); (5%uint63, 63%uint63); (46%uint63, 38%uint63); (46%uint63, 38%uint63); (7%uint63, 59%uint63); (7%uint63, 59%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (5%uint63, 63%uint63); (6%uint63, 54%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (12%uint63, 38%uint63); (7%uint63, 8%uint63); (7%uint63, 9%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (6%uint63, 11%uint63); (7%uint63, 14%uint63); (6%uint63, 13%uint63); (7%uint63, 15%uint63); (10%uint63, 18%uint63); (10%uint63, 19%uint63); (22%uint63, 38%uint63); (24%uint63, 38%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (10%uint63, 32%uint63); (10%uint63, 33%uint63); (6%uint63, 28%uint63); (10%uint63, 34%uint63); (6%uint63, 29%uint63); (10%uint63, 34%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (7%uint63, 20%uint63); (7%uint63, 21%uint63); (7%uint63, 23%uint63); (7%uint63, 25%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (7%uint63, 25%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (42%uint63, 39%uint63); (43%uint63, 44%uint63); (7%uint63, 52%uint63); (7%uint63, 53%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (43%uint63, 44%uint63); (6%uint63, 60%uint63); (6%uint63, 60%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (43%uint63, 44%uint63); (10%uint63, 54%uint63); (10%uint63, 56%uint63); (45%uint63, 38%uint63); (7%uint63, 53%uint63); (46%uint63, 38%uint63); (7%uint63, 53%uint63); (7%uint63, 53%uint63); (46%uint63, 38%uint63); (7%uint63, 25%uint63); (10%uint63, 59%uint63); (7%uint63, 9%uint63); (10%uint63, 59%uint63)].
Local Definition dfa_21 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (18%uint63, 55%uint63); (19%uint63, 56%uint63); (22%uint63, 57%uint63); (23%uint63, 58%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (5%uint63, 20%uint63); (5%uint63, 21%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (6%uint63, 28%uint63); (6%uint63, 29%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (36%uint63, 58%uint63); (37%uint63, 58%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (6%uint63, 35%uint63); (6%uint63, 35%uint63); (5%uint63, 33%uint63); (37%uint63, 58%uint63); (4%uint63, 34%uint63); (4%uint63, 34%uint63); (42%uint63, 39%uint63); (43%uint63, 39%uint63); (23%uint63, 59%uint63); (23%uint63, 60%uint63); (4%uint63, 17%uint63); (4%uint63, 17%uint63); (23%uint63, 60%uint63); (4%uint63, 17%uint63); (4%uint63, 17%uint63); (4%uint63, 17%uint63); (4%uint63, 17%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (5%uint63, 15%uint63); (42%uint63, 61%uint63); (42%uint63, 62%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (45%uint63, 39%uint63); (46%uint63, 39%uint63); (47%uint63, 39%uint63)].
Local Definition dfa_22 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (11%uint63, 2%uint63); (14%uint63, 3%uint63); (17%uint63, 38%uint63); (57%uint63, 8%uint63); (58%uint63, 9%uint63); (59%uint63, 12%uint63); (60%uint63, 13%uint63); (14%uint63, 15%uint63); (14%uint63, 16%uint63); (10%uint63, 4%uint63); (10%uint63, 5%uint63); (14%uint63, 20%uint63); (14%uint63, 22%uint63); (10%uint63, 6%uint63); (24%uint63, 38%uint63); (26%uint63, 38%uint63); (10%uint63, 7%uint63); (60%uint63, 25%uint63); (60%uint63, 27%uint63); (28%uint63, 38%uint63); (60%uint63, 30%uint63); (29%uint63, 38%uint63); (60%uint63, 31%uint63); (10%uint63, 18%uint63); (14%uint63, 34%uint63); (10%uint63, 19%uint63); (14%uint63, 36%uint63); (10%uint63, 21%uint63); (10%uint63, 23%uint63); (14%uint63, 37%uint63); (14%uint63, 37%uint63); (10%uint63, 35%uint63); (10%uint63, 35%uint63); (32%uint63, 38%uint63); (60%uint63, 31%uint63); (33%uint63, 38%uint63); (33%uint63, 38%uint63); (48%uint63, 39%uint63); (49%uint63, 44%uint63); (61%uint63, 42%uint63); (62%uint63, 43%uint63); (14%uint63, 45%uint63); (14%uint63, 47%uint63); (49%uint63, 63%uint63); (29%uint63, 38%uint63); (60%uint63, 31%uint63); (29%uint63, 38%uint63); (10%uint63, 40%uint63); (10%uint63, 41%uint63); (62%uint63, 51%uint63); (14%uint63, 47%uint63); (62%uint63, 53%uint63); (14%uint63, 47%uint63); (62%uint63, 43%uint63); (62%uint63, 43%uint63); (62%uint63, 43%uint63); (10%uint63, 5%uint63); (10%uint63, 5%uint63); (10%uint63, 5%uint63); (10%uint63, 5%uint63); (10%uint63, 5%uint63); (10%uint63, 5%uint63); (49%uint63, 63%uint63)].
Local Definition dfa_23 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (17%uint63, 38%uint63); (19%uint63, 38%uint63); (5%uint63, 16%uint63); (5%uint63, 18%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (6%uint63, 8%uint63); (4%uint63, 24%uint63); (6%uint63, 9%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (6%uint63, 12%uint63); (6%uint63, 13%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 32%uint63); (5%uint63, 33%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (36%uint63, 38%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 33%uint63); (41%uint63, 39%uint63); (42%uint63, 40%uint63); (42%uint63, 60%uint63); (4%uint63, 62%uint63); (4%uint63, 63%uint63); (50%uint63, 38%uint63); (51%uint63, 38%uint63); (51%uint63, 38%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 27%uint63); (4%uint63, 27%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (19%uint63, 38%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (5%uint63, 23%uint63); (5%uint63, 23%uint63)].
Local Definition dfa_24 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (13%uint63, 38%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 16%uint63); (7%uint63, 17%uint63); (6%uint63, 8%uint63); (10%uint63, 14%uint63); (10%uint63, 15%uint63); (6%uint63, 9%uint63); (24%uint63, 38%uint63); (25%uint63, 38%uint63); (10%uint63, 20%uint63); (10%uint63, 21%uint63); (7%uint63, 28%uint63); (7%uint63, 29%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (7%uint63, 30%uint63); (7%uint63, 31%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (10%uint63, 35%uint63); (10%uint63, 36%uint63); (10%uint63, 37%uint63); (10%uint63, 37%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (7%uint63, 31%uint63); (32%uint63, 38%uint63); (33%uint63, 38%uint63); (33%uint63, 38%uint63); (43%uint63, 39%uint63); (44%uint63, 42%uint63); (7%uint63, 49%uint63); (7%uint63, 53%uint63); (44%uint63, 42%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (59%uint63, 38%uint63); (60%uint63, 38%uint63); (7%uint63, 31%uint63); (60%uint63, 38%uint63); (10%uint63, 45%uint63); (7%uint63, 53%uint63); (7%uint63, 53%uint63); (7%uint63, 53%uint63); (10%uint63, 46%uint63); (44%uint63, 61%uint63); (44%uint63, 62%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (44%uint63, 63%uint63); (6%uint63, 47%uint63); (6%uint63, 47%uint63); (44%uint63, 42%uint63); (44%uint63, 42%uint63); (44%uint63, 42%uint63)].
Local Definition dfa_25 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (7%uint63, 38%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (4%uint63, 10%uint63); (4%uint63, 12%uint63); (5%uint63, 11%uint63); (5%uint63, 13%uint63); (5%uint63, 16%uint63); (6%uint63, 14%uint63); (5%uint63, 18%uint63); (6%uint63, 15%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (6%uint63, 17%uint63); (22%uint63, 38%uint63); (6%uint63, 19%uint63); (23%uint63, 38%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 31%uint63); (6%uint63, 32%uint63); (6%uint63, 33%uint63); (6%uint63, 34%uint63); (6%uint63, 34%uint63); (5%uint63, 24%uint63); (5%uint63, 25%uint63); (5%uint63, 26%uint63); (5%uint63, 27%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (36%uint63, 38%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 27%uint63); (40%uint63, 39%uint63); (41%uint63, 46%uint63); (4%uint63, 44%uint63); (4%uint63, 45%uint63); (4%uint63, 60%uint63); (4%uint63, 60%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (41%uint63, 59%uint63); (42%uint63, 38%uint63); (55%uint63, 46%uint63); (56%uint63, 46%uint63); (57%uint63, 46%uint63); (58%uint63, 46%uint63); (58%uint63, 46%uint63); (43%uint63, 38%uint63); (43%uint63, 38%uint63); (4%uint63, 61%uint63); (4%uint63, 62%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (41%uint63, 59%uint63); (5%uint63, 27%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63)].
Local Definition dfa_26 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (8%uint63, 3%uint63); (10%uint63, 38%uint63); (4%uint63, 5%uint63); (6%uint63, 12%uint63); (4%uint63, 7%uint63); (6%uint63, 13%uint63); (4%uint63, 9%uint63); (6%uint63, 22%uint63); (4%uint63, 11%uint63); (6%uint63, 23%uint63); (8%uint63, 14%uint63); (8%uint63, 15%uint63); (18%uint63, 54%uint63); (20%uint63, 56%uint63); (26%uint63, 59%uint63); (27%uint63, 60%uint63); (4%uint63, 19%uint63); (6%uint63, 28%uint63); (4%uint63, 21%uint63); (6%uint63, 29%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (8%uint63, 35%uint63); (8%uint63, 36%uint63); (8%uint63, 37%uint63); (8%uint63, 37%uint63); (6%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 32%uint63); (33%uint63, 60%uint63); (34%uint63, 60%uint63); (34%uint63, 60%uint63); (44%uint63, 39%uint63); (46%uint63, 40%uint63); (46%uint63, 53%uint63); (50%uint63, 61%uint63); (52%uint63, 62%uint63); (52%uint63, 62%uint63); (4%uint63, 45%uint63); (6%uint63, 49%uint63); (4%uint63, 47%uint63); (6%uint63, 51%uint63); (6%uint63, 31%uint63); (8%uint63, 41%uint63); (4%uint63, 48%uint63); (8%uint63, 42%uint63); (4%uint63, 48%uint63); (46%uint63, 53%uint63); (44%uint63, 39%uint63); (6%uint63, 51%uint63); (44%uint63, 39%uint63); (6%uint63, 51%uint63); (6%uint63, 51%uint63); (44%uint63, 39%uint63); (44%uint63, 39%uint63); (44%uint63, 39%uint63); (44%uint63, 39%uint63); (8%uint63, 15%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_009_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0LC_1LE---_0LG0RB_1RA0RE_1LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0RC_1RE---_0RG0LB_1LA0LE_1RA0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LF_1RE1LF_1LC0RA_0LE0LC_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD0RF_1LE1RF_1RC0LA_0RE0RC_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_02 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD0LC_0RE0LE_1RA0RF_1LG---_0LG0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LD0RC_0LE0RE_1LA0LF_1RG---_0RG0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_03 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD0LE_1RG1RE_1LF0RE_0LA1LC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LD0RE_1LG1LE_1RF0LE_0RA1RC_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LF0LD_0RE0RF_1RA1RG_1RD1LC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0RF0RD_0LE0LF_1LA1LG_1LD1RC_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LF0LD_0RE0RG_1RA0LF_1RG1LC_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0RF0RD_0LE0LG_1LA0RF_1LG1RC_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_0LE1LG_1RC1RF_0RE---_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_0RE1RG_1LC1LF_0LE---_1LD1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_0LE1LG_1RC1RF_0RE---_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_0RE1RG_1LC1LF_0LE---_1LE0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_0LE1LG_1RC1RF_0RE---_1RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_0RE1RG_1LC1LF_0LE---_1LE1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1LE1LE_1RD1RF_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1RE1RE_1LD1LF_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1LE1LE_1RF0RD_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1RE1RE_1LF0LD_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1LE1LE_1RF1RF_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1RE1RE_1LF1LF_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1RA1LE_1RD1RF_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1LA1RE_1LD1LF_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1RA1LE_1RF0RD_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1LA1RE_1LF0LD_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1RA1LE_1RF1RF_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1LA1RE_1LF1LF_1LC1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_15 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1RE1LG_1RF---_0RC0RE_0LD0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1LE1RG_1LF---_0LC0LE_0RD0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_16 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_1RE1LG_1RF---_0RC0RE_1RB0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_1LE1RG_1LF---_0LC0LE_1LB0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_17 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_0LE1LD_1RF1RG_1RC1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_0RE1RD_1LF1LG_1LC1LG_0LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_18 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1RC1LE_0RF0LF_1RD1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA1LD_1LC1RE_0LF0RF_1LD1LG_0LD---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_19 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD0LC_1RE0LE_0LA0RF_1RD0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RD0RC_1LE0RE_0RA0LF_1LD0LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_20 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LE0RD_1LE1RE_1RF1LA_---0RG_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RE0LD_1RE1LE_1LF1RA_---0LG_1LC0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_21 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RF0RD_1RC1LE_0LD0LC_1RA0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_1LF0LD_1LC1RE_0RD0RC_1LA0LG_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_22 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1RC_1LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_23 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0LE_1RE1LC_0RF0RD_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1LC_0RD0RE_1LE1RC_0LF0LD_1LA1LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_24 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0LE_1RG1LC_0RF0RG_1RA0LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RA1LC_0RD0RE_1LG1RC_0LF0LG_1LA0RD_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_25 : ~halts (TM_from_str "1RB0LB_1LB0LC_1RD0LG_0RE---_1RB1RF_1RA0RD_0LC0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RB0RC_1LD0RG_0LE---_1LB1LF_1LA0LD_0RC0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_26 : ~halts (TM_from_str "1RB0LB_1LB0RC_0RE0LD_0LC1RG_1RF---_1RG0RA_1LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RB0LC_0LE0RD_0RC1LG_1LF---_1LG0LA_1RD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_27 : ~halts (TM_from_str "1RB0LB_1LC---_1LE0LD_1RE0RG_1LF0RD_1RE1LC_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC---_1RE0RD_1LE0LG_1RF0LD_1LE1RC_0LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_28 : ~halts (TM_from_str "1RB0LB_1LC---_1LE0LD_1RE0RG_1LF0RD_1RG1LC_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC---_1RE0RD_1LE0LG_1RF0LD_1LG1RC_0LA1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_29 : ~halts (TM_from_str "1RB0LB_1LC---_1RG1RD_0RA1LE_0RA0LF_1LD0RC_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC---_1LG1LD_0LA1RE_0LA0RF_1RD0LC_1LF0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_30 : ~halts (TM_from_str "1RB0LB_1LC0LA_1LD1LB_1RE0RD_1RB0RF_---1RG_1RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RA_1RD1RB_1LE0LD_1LB0LF_---1LG_1LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_31 : ~halts (TM_from_str "1RB0LB_1LC0LA_1LD1LB_1RE0RD_1RB0RF_---1RG_1RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RA_1RD1RB_1LE0LD_1LB0LF_---1LG_1LC1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_32 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RE1LD_1LB0RF_1LG0RD_---1RC_1LB1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RA_1LE1RD_1RB0LF_1RG0LD_---1LC_1RB1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_33 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0LB_0RA1RC_0RG0RF_1LE---_1RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0RB_0LA1LC_0LG0LF_1RE---_1LD1LE") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_34 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0LB_0RA1RC_0RG0RF_1RE---_1RD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0RB_0LA1LC_0LG0LF_1LE---_1LD1RA") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_35 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RF0LD_1LA0RG_0RF0RB_1RD1RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RE_1LF0RD_1RA0LG_0LF0LB_1LD1LE_0RD---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_36 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RF0LD_1LA1LA_0RF0RB_1RG1RE_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RE_1LF0RD_1RA1RA_0LF0LB_1LG1LE_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_37 : ~halts (TM_from_str "1RB0LB_1LC0LF_0RD0LC_1LE0LF_0RA1RE_1RF0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_0LD0RC_1RE0RF_0LA1LE_1LF0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_38 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LB_0RA1RE_1RD1LA_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RB_0LA1LE_1LD1RA_0LE0LG_1LF---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_39 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LB_0RA1RE_1RD1RF_0RE0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RB_0LA1LE_1LD1LF_0LE0LG_1RF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_40 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LB_0RA1RE_1RD1RF_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RB_0LA1LE_1LD1LF_0LE0LG_1LF---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_41 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RG0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LG0LC_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_42 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE1RD_0LD1LA_0RA1RC_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE1LD_0RD1RA_0LA1LC_0LC0LG_1LF---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_43 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE1RD_0RC1LA_0RA1RC_0RC0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE1LD_0LC1RA_0LA1LC_0LC0LG_1LF---") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_44 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LE1RD_1RC1LA_0RD1RF_0RA---_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RG_0RE1LD_1LC1RA_0LD1LF_0LA---_1LE0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_45 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1RE---_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1LE---_0RC0LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_46 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LD0LC_1RE1LB_---0RF_1RB0RG_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LA_1RD0RC_1LE1RB_---0LF_1LB0LG_0LE1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_47 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF1LA_0LF0RE_1RA1RF_0LA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RF1RA_0RF0LE_1LA1LF_0RA0LG_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_48 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_0LB1LA_0RG---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_0RB1RA_0LG---_0RC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_49 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_1LE1LF_0RG0RC_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_1RE1RF_0LG0LC_---1RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_50 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_1LE1LF_1RG0RC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_1RE1RF_1LG0LC_---0RF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_51 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_1LE1LF_1RG0RC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_1RE1RF_1LG0LC_---0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_52 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE0LG_1LB0RF_0RC0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE0RG_1RB0LF_0LC0LG_1LC---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_53 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE0RF_0RG1RA_0RE---_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE0LF_0LG1LA_0LE---_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_54 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE0RG_0LC1LF_1RA0RF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE0LG_0RC1RF_1LA0LF_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_55 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE1RG_1LF0RD_0LC0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE1LG_1RF0LD_0RC0LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_56 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LB_1RG1RE_1RB1RF_1RC1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RB_1LG1LE_1LB1LF_1LC1RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_57 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RA1RE_1RG1RF_1LA0LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LA1LE_1LG1LF_1RA0RC_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_58 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF1LA_1RG0LE_0RC0LF_1LE1LB_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LF1RA_1LG0RE_0LC0RF_1RE1RB_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_59 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0LD_1RA0LA_1RF0LG_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD0RD_1LA0RA_1LF0RG_1LA1LG_0LA---") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_60 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0LD_1RA0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD0RD_1LA0RA_1LF1LB_1LA1LG_0LA---") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_61 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE1LD_0LB0RF_1RA1RG_0LA0LF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE1RD_0RB0LF_1LA1LG_0RA0RF_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_62 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LA0LB_0RA0RD_1RE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1RA0RB_0LA0LD_1LE1LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_63 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1RA0LA_1RF0LG_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC0RD_1LA0RA_1LF0RG_1LA1LG_0LA---") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_64 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1RA0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC0RD_1LA0RA_1LF1LB_1LA1LG_0LA---") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_65 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RD0LD_1RA0LA_1RF0LG_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LD0RD_1LA0RA_1LF0RG_1LA1LG_0LA---") dfa_21 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_66 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RD0LD_1RA0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LD0RD_1LA0RA_1LF1LB_1LA1LG_0LA---") dfa_22 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_67 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_1LE0RE_0RA1RF_0RD1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_1RE0LE_0LA1LF_0LD1LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_68 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RD0LC_1RF1LA_1RG1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_0LD0RC_1LF1RA_1LG1LA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_69 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC1RG_1RD0RF_1RC0RA_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC1LG_1LD0LF_1LC0LA_---1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_70 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LC_0RF0RA_0RG1LA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RC_0LF0LA_0LG1RA_1RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_71 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LC_0RF0RA_0RG1LD_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RC_0LF0LA_0LG1RD_1RB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_72 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LC_1RF0RA_1RG0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RC_1LF0LA_1LG0LE_0RD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_73 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1RA0LA_1RF0LG_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1LA0RA_1LF0RG_1LA1LG_0LA---") dfa_23 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_74 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1RA0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1LA0RA_1LF1LB_1LA1LG_0LA---") dfa_24 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_75 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1RC0LA_1RF0LG_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1LC0RA_1LF0RG_1LA1LG_0LA---") dfa_23 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_76 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1RC0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1LC0RA_1LF1LB_1LA1LG_0LA---") dfa_24 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_77 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_0RB0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_0LB0RA_1LF1LB_1LA1LG_0LA---") dfa_25 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_78 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LB0RE_0RA1RF_0LC1RG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RB0LE_0LA1LF_0RC1LG_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_009_79 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1RA0LA_1RF1RB_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1LA0RA_1LF1LB_1LA1LG_0LA---") dfa_26 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_009_80 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0RD_---0RC_1LF0LG_1LA1RB_0RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0LD_---0LC_1RF0RG_1RA1LB_0LA0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_81 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_1LE0RA_1RD0LC_1LE1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RA0RD_1RE0LA_1LD0RC_1RE1LG_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_009_82 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LC1LD_0LE0RA_1RF0RA_1RA1RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RC1RD_0RE0LA_1LF0LA_1LA1LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_83 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RB_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LB_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_84 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RB_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LB_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_85 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RC_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LC_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_86 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RC_1RC1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LC_1LC1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_87 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RC_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LC_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_88 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RD_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LD_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_89 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RD_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LD_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_90 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RF_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LF_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_91 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RF_1RB1LB_1RG1RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LF_1LB1RB_1LG1LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_92 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RF_1RD1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LF_1LD1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_93 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RF_1RD1LB_1RG1RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LF_1LD1RB_1LG1LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_94 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RF_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LF_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_95 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LA_0RD1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RA_0LD1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_96 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LA_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RA_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_97 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LA_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RA_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_98 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LB_1RB1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RB_1LB1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_009_99 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1LB_1RF1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1RB_1LF1RB_1LG0LF_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
