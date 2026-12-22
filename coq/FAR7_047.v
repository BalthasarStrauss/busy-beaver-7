(* FAR7_047.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 47/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (35%uint63, 2%uint63); (37%uint63, 3%uint63); (38%uint63, 4%uint63); (39%uint63, 5%uint63); (40%uint63, 6%uint63); (41%uint63, 7%uint63); (42%uint63, 8%uint63); (43%uint63, 9%uint63); (44%uint63, 10%uint63); (44%uint63, 10%uint63); (12%uint63, 31%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (12%uint63, 33%uint63); (13%uint63, 22%uint63); (12%uint63, 31%uint63); (13%uint63, 22%uint63); (12%uint63, 31%uint63); (14%uint63, 23%uint63); (35%uint63, 30%uint63); (14%uint63, 23%uint63); (35%uint63, 32%uint63); (35%uint63, 57%uint63); (35%uint63, 59%uint63); (35%uint63, 61%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (35%uint63, 63%uint63); (15%uint63, 24%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (12%uint63, 31%uint63); (13%uint63, 22%uint63); (12%uint63, 31%uint63); (13%uint63, 22%uint63); (12%uint63, 31%uint63); (13%uint63, 22%uint63); (12%uint63, 31%uint63); (13%uint63, 22%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (11%uint63, 2%uint63); (11%uint63, 3%uint63); (11%uint63, 4%uint63); (11%uint63, 5%uint63); (11%uint63, 6%uint63); (11%uint63, 7%uint63); (11%uint63, 8%uint63); (11%uint63, 9%uint63); (11%uint63, 10%uint63); (11%uint63, 10%uint63); (34%uint63, 61%uint63); (36%uint63, 63%uint63); (38%uint63, 63%uint63); (40%uint63, 63%uint63); (42%uint63, 63%uint63); (44%uint63, 63%uint63); (46%uint63, 63%uint63); (48%uint63, 63%uint63); (48%uint63, 63%uint63); (11%uint63, 49%uint63); (30%uint63, 35%uint63); (11%uint63, 51%uint63); (32%uint63, 37%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (36%uint63, 63%uint63); (11%uint63, 3%uint63); (15%uint63, 24%uint63); (11%uint63, 53%uint63); (15%uint63, 24%uint63); (11%uint63, 55%uint63); (15%uint63, 24%uint63); (11%uint63, 57%uint63); (15%uint63, 24%uint63); (11%uint63, 59%uint63); (15%uint63, 24%uint63); (11%uint63, 59%uint63); (15%uint63, 24%uint63); (50%uint63, 39%uint63); (34%uint63, 61%uint63); (52%uint63, 41%uint63); (34%uint63, 61%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 21%uint63); (13%uint63, 22%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (20%uint63, 29%uint63); (38%uint63, 2%uint63); (40%uint63, 3%uint63); (42%uint63, 4%uint63); (44%uint63, 5%uint63); (46%uint63, 6%uint63); (48%uint63, 7%uint63); (50%uint63, 8%uint63); (52%uint63, 9%uint63); (54%uint63, 10%uint63); (54%uint63, 10%uint63); (12%uint63, 31%uint63); (12%uint63, 33%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (12%uint63, 35%uint63); (14%uint63, 23%uint63); (12%uint63, 31%uint63); (14%uint63, 23%uint63); (12%uint63, 31%uint63); (15%uint63, 24%uint63); (12%uint63, 31%uint63); (15%uint63, 24%uint63); (42%uint63, 34%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (42%uint63, 36%uint63); (38%uint63, 2%uint63); (14%uint63, 23%uint63); (38%uint63, 2%uint63); (14%uint63, 23%uint63); (38%uint63, 2%uint63); (14%uint63, 23%uint63); (14%uint63, 23%uint63); (14%uint63, 23%uint63); (12%uint63, 31%uint63); (12%uint63, 31%uint63); (12%uint63, 31%uint63); (12%uint63, 31%uint63); (12%uint63, 31%uint63); (12%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (62%uint63, 21%uint63); (2%uint63, 54%uint63); (62%uint63, 21%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 48%uint63); (58%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 4%uint63); (41%uint63, 8%uint63); (11%uint63, 16%uint63); (43%uint63, 13%uint63); (45%uint63, 14%uint63); (28%uint63, 10%uint63); (5%uint63, 7%uint63); (35%uint63, 15%uint63); (18%uint63, 48%uint63); (63%uint63, 20%uint63); (39%uint63, 17%uint63); (5%uint63, 9%uint63); (5%uint63, 12%uint63); (19%uint63, 50%uint63); (52%uint63, 23%uint63); (21%uint63, 53%uint63); (63%uint63, 25%uint63); (63%uint63, 29%uint63); (5%uint63, 22%uint63); (63%uint63, 34%uint63); (54%uint63, 24%uint63); (52%uint63, 33%uint63); (30%uint63, 53%uint63); (5%uint63, 27%uint63); (37%uint63, 53%uint63); (62%uint63, 26%uint63); (45%uint63, 47%uint63); (5%uint63, 31%uint63); (63%uint63, 56%uint63); (62%uint63, 32%uint63); (42%uint63, 53%uint63); (52%uint63, 51%uint63); (5%uint63, 36%uint63); (45%uint63, 57%uint63); (62%uint63, 38%uint63); (63%uint63, 56%uint63); (42%uint63, 53%uint63); (45%uint63, 60%uint63); (39%uint63, 49%uint63); (41%uint63, 8%uint63); (63%uint63, 56%uint63); (41%uint63, 8%uint63); (39%uint63, 55%uint63); (41%uint63, 8%uint63); (39%uint63, 58%uint63); (5%uint63, 40%uint63); (52%uint63, 23%uint63); (21%uint63, 53%uint63); (52%uint63, 23%uint63); (52%uint63, 51%uint63); (63%uint63, 20%uint63); (52%uint63, 23%uint63); (45%uint63, 60%uint63); (21%uint63, 53%uint63); (5%uint63, 59%uint63); (5%uint63, 44%uint63); (21%uint63, 53%uint63); (62%uint63, 38%uint63); (5%uint63, 46%uint63); (39%uint63, 58%uint63); (45%uint63, 60%uint63); (41%uint63, 8%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (16%uint63, 48%uint63); (19%uint63, 45%uint63); (14%uint63, 47%uint63); (12%uint63, 36%uint63); (14%uint63, 50%uint63); (14%uint63, 52%uint63); (14%uint63, 54%uint63); (14%uint63, 56%uint63); (14%uint63, 58%uint63); (14%uint63, 58%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (19%uint63, 45%uint63); (13%uint63, 23%uint63); (18%uint63, 22%uint63); (12%uint63, 49%uint63); (12%uint63, 51%uint63); (12%uint63, 53%uint63); (12%uint63, 55%uint63); (12%uint63, 57%uint63); (12%uint63, 59%uint63); (12%uint63, 60%uint63); (20%uint63, 10%uint63); (12%uint63, 60%uint63); (15%uint63, 21%uint63); (17%uint63, 37%uint63); (13%uint63, 25%uint63); (15%uint63, 31%uint63); (13%uint63, 26%uint63); (15%uint63, 32%uint63); (13%uint63, 27%uint63); (15%uint63, 33%uint63); (13%uint63, 28%uint63); (15%uint63, 34%uint63); (13%uint63, 29%uint63); (15%uint63, 34%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (18%uint63, 35%uint63); (18%uint63, 35%uint63); (63%uint63, 38%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 38%uint63); (2%uint63, 39%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (52%uint63, 21%uint63); (2%uint63, 45%uint63); (54%uint63, 21%uint63); (2%uint63, 47%uint63); (54%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (2%uint63, 59%uint63); (46%uint63, 21%uint63); (2%uint63, 59%uint63); (48%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 53%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (6%uint63, 3%uint63); (14%uint63, 38%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (40%uint63, 15%uint63); (41%uint63, 16%uint63); (42%uint63, 18%uint63); (5%uint63, 7%uint63); (5%uint63, 8%uint63); (5%uint63, 9%uint63); (43%uint63, 25%uint63); (4%uint63, 17%uint63); (21%uint63, 48%uint63); (22%uint63, 49%uint63); (5%uint63, 13%uint63); (23%uint63, 49%uint63); (44%uint63, 31%uint63); (45%uint63, 32%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (46%uint63, 33%uint63); (30%uint63, 49%uint63); (5%uint63, 19%uint63); (5%uint63, 20%uint63); (5%uint63, 24%uint63); (46%uint63, 33%uint63); (4%uint63, 34%uint63); (35%uint63, 49%uint63); (36%uint63, 49%uint63); (36%uint63, 49%uint63); (5%uint63, 29%uint63); (4%uint63, 37%uint63); (4%uint63, 37%uint63); (5%uint63, 29%uint63); (56%uint63, 39%uint63); (57%uint63, 47%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (4%uint63, 54%uint63); (4%uint63, 54%uint63); (4%uint63, 54%uint63); (4%uint63, 54%uint63); (4%uint63, 54%uint63); (57%uint63, 47%uint63); (56%uint63, 58%uint63); (56%uint63, 59%uint63); (43%uint63, 25%uint63); (5%uint63, 50%uint63); (43%uint63, 25%uint63); (5%uint63, 60%uint63); (5%uint63, 62%uint63); (5%uint63, 52%uint63); (4%uint63, 51%uint63); (4%uint63, 55%uint63); (57%uint63, 47%uint63); (57%uint63, 47%uint63); (42%uint63, 18%uint63); (57%uint63, 47%uint63); (42%uint63, 18%uint63); (57%uint63, 47%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (23%uint63, 4%uint63); (3%uint63, 9%uint63); (24%uint63, 5%uint63); (12%uint63, 10%uint63); (13%uint63, 11%uint63); (24%uint63, 14%uint63); (24%uint63, 15%uint63); (24%uint63, 16%uint63); (6%uint63, 9%uint63); (7%uint63, 9%uint63); (8%uint63, 9%uint63); (44%uint63, 37%uint63); (46%uint63, 38%uint63); (17%uint63, 20%uint63); (18%uint63, 21%uint63); (19%uint63, 22%uint63); (54%uint63, 42%uint63); (58%uint63, 47%uint63); (59%uint63, 48%uint63); (25%uint63, 9%uint63); (26%uint63, 9%uint63); (27%uint63, 9%uint63); (23%uint63, 4%uint63); (23%uint63, 4%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 63%uint63); (24%uint63, 33%uint63); (24%uint63, 34%uint63); (24%uint63, 35%uint63); (24%uint63, 36%uint63); (24%uint63, 36%uint63); (50%uint63, 39%uint63); (52%uint63, 40%uint63); (61%uint63, 45%uint63); (61%uint63, 45%uint63); (13%uint63, 41%uint63); (13%uint63, 43%uint63); (60%uint63, 9%uint63); (62%uint63, 9%uint63); (28%uint63, 9%uint63); (13%uint63, 53%uint63); (29%uint63, 9%uint63); (23%uint63, 4%uint63); (62%uint63, 9%uint63); (23%uint63, 4%uint63); (13%uint63, 55%uint63); (13%uint63, 56%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (59%uint63, 48%uint63); (30%uint63, 9%uint63); (23%uint63, 4%uint63); (31%uint63, 9%uint63); (32%uint63, 9%uint63); (59%uint63, 48%uint63); (23%uint63, 4%uint63); (23%uint63, 4%uint63); (24%uint63, 63%uint63); (59%uint63, 48%uint63); (24%uint63, 63%uint63); (49%uint63, 22%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 6%uint63); (39%uint63, 4%uint63); (42%uint63, 5%uint63); (15%uint63, 7%uint63); (16%uint63, 8%uint63); (9%uint63, 6%uint63); (10%uint63, 6%uint63); (11%uint63, 6%uint63); (42%uint63, 12%uint63); (42%uint63, 13%uint63); (42%uint63, 14%uint63); (17%uint63, 18%uint63); (20%uint63, 19%uint63); (21%uint63, 22%uint63); (55%uint63, 37%uint63); (56%uint63, 40%uint63); (58%uint63, 47%uint63); (43%uint63, 6%uint63); (44%uint63, 6%uint63); (59%uint63, 48%uint63); (60%uint63, 49%uint63); (46%uint63, 6%uint63); (50%uint63, 38%uint63); (51%uint63, 41%uint63); (29%uint63, 6%uint63); (52%uint63, 45%uint63); (52%uint63, 45%uint63); (30%uint63, 6%uint63); (42%uint63, 23%uint63); (42%uint63, 24%uint63); (34%uint63, 6%uint63); (35%uint63, 6%uint63); (36%uint63, 6%uint63); (42%uint63, 26%uint63); (42%uint63, 27%uint63); (42%uint63, 27%uint63); (16%uint63, 25%uint63); (53%uint63, 6%uint63); (39%uint63, 4%uint63); (16%uint63, 28%uint63); (54%uint63, 6%uint63); (39%uint63, 4%uint63); (42%uint63, 61%uint63); (42%uint63, 62%uint63); (54%uint63, 6%uint63); (42%uint63, 63%uint63); (16%uint63, 31%uint63); (16%uint63, 32%uint63); (16%uint63, 33%uint63); (60%uint63, 49%uint63); (60%uint63, 49%uint63); (60%uint63, 49%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (36%uint63, 6%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (39%uint63, 4%uint63); (21%uint63, 22%uint63); (21%uint63, 22%uint63); (21%uint63, 22%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 28%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 30%uint63); (7%uint63, 32%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 34%uint63); (12%uint63, 36%uint63); (2%uint63, 11%uint63); (14%uint63, 38%uint63); (2%uint63, 13%uint63); (16%uint63, 40%uint63); (2%uint63, 15%uint63); (18%uint63, 43%uint63); (2%uint63, 17%uint63); (20%uint63, 47%uint63); (2%uint63, 19%uint63); (20%uint63, 47%uint63); (2%uint63, 19%uint63); (41%uint63, 40%uint63); (42%uint63, 40%uint63); (42%uint63, 40%uint63); (2%uint63, 21%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (2%uint63, 23%uint63); (44%uint63, 28%uint63); (2%uint63, 52%uint63); (45%uint63, 28%uint63); (2%uint63, 53%uint63); (46%uint63, 28%uint63); (2%uint63, 54%uint63); (51%uint63, 28%uint63); (2%uint63, 58%uint63); (55%uint63, 28%uint63); (2%uint63, 60%uint63); (56%uint63, 28%uint63); (2%uint63, 60%uint63); (57%uint63, 28%uint63); (2%uint63, 17%uint63); (2%uint63, 17%uint63); (62%uint63, 28%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (62%uint63, 28%uint63); (29%uint63, 32%uint63); (31%uint63, 32%uint63); (33%uint63, 32%uint63); (2%uint63, 59%uint63); (24%uint63, 36%uint63); (25%uint63, 36%uint63); (26%uint63, 36%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (27%uint63, 36%uint63); (35%uint63, 32%uint63); (27%uint63, 36%uint63); (37%uint63, 32%uint63); (2%uint63, 63%uint63); (39%uint63, 32%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_047_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LF1RD_---1LB_1LA1LB_1RA0RC_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1RF1LD_---1RB_1RA1RB_1LA0LC_0LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_0RF0RB_1RF0LC_0RA1RA_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RB_0LF0LB_1LF0RC_0LA1LA_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LD_1RE1RF_1LB0RD_0LC1RA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RD_1LE1LF_1RB0LD_0RC1LA_1LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_03 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LD_1RE1RF_1LB0RD_0LC1RA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RD_1LE1LF_1RB0LD_0RC1LA_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD1LB_---1RB_1LB0RF_1RA1RC_0LF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD1RB_---1LB_1RB0LF_1LA1LC_0RF1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_05 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD1LB_---1RB_1LB0RF_1RA1RC_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD1RB_---1LB_1RB0LF_1LA1LC_1RC1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_06 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1RD_1LD1LB_0LB0RC_0RA1RC_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF1LD_1RD1RB_0RB0LC_0LA1LC_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_07 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF1RD_1RB1LB_1LF0LD_0LC0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF1LD_1LB1RB_1RF0RD_0RC0LA_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD1LB_---0LE_1RA1RC_1LB0RE_0LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD1RB_---0RE_1LA1LC_1RB0LE_0RE1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD1LB_---0LE_1RA1RC_1LB0RE_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD1RB_---0RE_1LA1LC_1RB0LE_1RC1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE1RD_1LA0RB_1RD0LD_0RE0LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RE1LD_1RA0LB_1LD0RD_0LE0RB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RA0RD_1RC1LE_0RF0LC_---1LG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LA0LD_1LC1RE_0LF0RC_---1RG_0RD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RA0RD_1RC1LE_1RF0LC_---1LG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LA0LD_1LC1RE_1LF0RC_---1RG_0RD0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD0RC_1RE1RA_1LB0LF_0LE0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD0LC_1LE1LA_1RB0RF_0RE0RD_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE1LD_1LB0LC_1RF0RE_0RA1RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE1RD_1RB0RC_1LF0LE_0LA1LA_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_15 : ~halts (TM_from_str "1RB0RG_1LC0LG_---0RD_1RF1LE_0LD0LF_1RA0RD_0LD1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RG_---0LD_1LF1RE_0RD0RF_1LA0LD_0RD1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0RE0LF_1LF1RD_1RB0LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0LE0RF_1RF1LD_1LB0RD_1LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0RE0RB_1LF1RD_1RB---_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0LE0LB_1RF1LD_1LB---_1LE0RA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0RE0RB_1LF1RD_1RB---_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0LE0LB_1RF1LD_1LB---_1LE0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RD0LB_1RB0LE_1LF1LD_1LD0LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LD0RB_1LB0RE_1RF1RD_1RD0RB_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_1LB1RG_1LF0LE_1RA0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_1RB1LG_1RF0RE_1LA0RB_0LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE0RG_0LC0LE_1LA1RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE0LG_0RC0RE_1RA1LE_0LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1LE0LA_0RF0LC_---1RD_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1RE0RA_0LF0RC_---1LD_0LE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1LE1LB_0RF0LC_---1RG_1RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1RE1RB_0LF0RC_---1LG_1LE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1LE1RG_1RF0LC_---1RA_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1RE1LG_1LF0RC_---1LA_0LE0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_25 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_---0RF_1RD1RA_0RF1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_---0LF_1LD1LA_0LF1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_26 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LB_---0RF_1RA0RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RB_---0LF_1LA0LD_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_27 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LB_---0RF_1RA1RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RB_---0LF_1LA1LD_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_28 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LB_---1RF_0LA0RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RB_---1LF_0RA0LD_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_29 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LB_---1RF_0LA1RD_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RB_---1LF_0RA1LD_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_30 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE0LE_0LC1LF_0RC0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE0RE_0RC1RF_0LC0RB_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_31 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RC0LD_1LE1RF_1LC0LB_1RE---_1LF0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LC0RD_1RE1LF_1RC0RB_1LE---_1RF0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_32 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RC0LD_1LE1RF_1LC0LB_1RE---_1RB0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LC0RD_1RE1LF_1RC0RB_1LE---_1LB0LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_33 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1LD0LE_1RF0LC_1RA1RE_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LD0RB_1RD0RE_1LF0RC_1LA1LE_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_34 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD1LC_---0RE_1LF0RB_0LA0LB_0LE1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LD1RC_---0LE_1RF0LB_0RA0RB_0RE1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_35 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0RD_1RC0LE_1LF0RA_1LD0LF_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0LD_1LC0RE_1RF0LA_1RD0RF_0LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_36 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0LE_1RF0LB_1RD1RC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE0RE_1LF0RB_1LD1LC_0LF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_37 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RA0LD_1LE---_0LF1RA_0LG0RD_1LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LC_0LA0RD_1RE---_0RF1LA_0RG0LD_1RA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_38 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_0LB1LF_1RA0RF_0LC0RC_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_0RB1RF_1LA0LF_0RC0LC_0RC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_39 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LB0LA_---0RF_1LD0RG_1RA1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_1RB0RA_---0LF_1RD0LG_1LA1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_40 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE0LE_0LC0LB_1RA0RC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_1RE0RE_0RC0RB_1LA0LC_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_41 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE1LC_1RE0RB_1RA1RC_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_1RE1RC_1LE0LB_1LA1LC_1RE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_42 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LB_1RA1RE_1RF1RG_---1LD_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RB_1LA1LE_1LF1LG_---1RD_1LB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_43 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RF_1LB1LD_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RC_1LE1LF_1RB1RD_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_44 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RF_1LB1LF_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RC_1LE1LF_1RB1RF_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_45 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RF_1LB1RD_0RA1LE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RC_1LE1LF_1RB1LD_0LA1RE_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_46 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RF_1LB1RD_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RC_1LE1LF_1RB1LD_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_47 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RF_1LB1RF_0RA1RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RC_1LE1LF_1RB1LF_0LA1LF_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_48 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0LB_1RF1RD_0LA0RA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD0RC_1LE0RB_1LF1LD_0RA0LA_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_49 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE0LD_1LC0RG_1RF1LG_---0RA_1RE0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE0RD_1RC0LG_1LF1RG_---0LA_1LE0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_50 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LC_0RE1RE_1RA1LF_0LG---_0LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LD_1LD0RC_0LE1LE_1LA1RF_0RG---_0RB0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_51 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LC1LD_1RE1LF_---1RF_1RA1LB_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RC1RD_1LE1RF_---1LF_1LA1RB_1LF0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_52 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1LE0LC_0RF0LB_1RA1LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0RC_1RE0RC_0LF0RB_1LA1RF_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_53 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LB_0LE0LC_1RF0RA_1RG---_0RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RB_0RE0RC_1LF0LA_1LG---_0LA1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_54 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LB_1RA0LC_---0RF_1LD1RF_0RD0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RB_1LA0RC_---0LF_1RD1LF_0LD0RB") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_55 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE1LD_0LB0RB_1RF1LF_0RA0LC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RE1RD_0RB0LB_1LF1RF_0LA0RC_1LE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_56 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LD_1RA0LF_0RD---_0LA1LG_0LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LD0RD_1LA0RF_0LD---_0RA1RG_0RB0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_57 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE1LD_0LB0RB_1RF0LE_0RA0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE1RD_0RB0LB_1LF0RE_0LA0RC_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_58 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE1LD_0LB0RD_1RF0LE_0RA0LC_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE1RD_0RB0LD_1LF0RE_0LA0RC_0LC---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_59 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0RE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_60 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1RB1RF_0RD0RA_0LA0LF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_1LB1LF_0LD0LA_0RA0RF_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_61 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1RE0LF_1RC1LD_1LC0LB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA0RD_1LE0RF_1LC1RD_1RC0RB_0RD---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_62 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RC0LD_0LE0LF_1RA0LD_1LD0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LC0RD_0RE0RF_1LA0RD_1RD0LE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_63 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LB_0RF0RA_1LD1RA_1LB0LF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RB_0LF0LA_1RD1LA_1RB0RF_0LC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_64 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LB_1LB0RA_1LF1RA_0RF0LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RB_1RB0LA_1RF1LA_0LF0RD_0LC---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_65 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LE0LF_1RA0LD_1LD0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LE0RD_0RE0RF_1LA0RD_1RD0LE_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_66 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1LB_0RA1LB_1RC1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1LE1RB_0LA1RB_1LC1LE_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_67 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LB0RD_0RF0RG_1RA1LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0RD_0RB0LD_0LF0LG_1LA1RA_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_68 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LB0RD_1RD0RG_1RA1LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0RD_0RB0LD_1LD0LG_1LA1RA_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_69 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0RE0LB_1LC---_1RA0LF_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RF0RD_0LE0RB_1RC---_1LA0RF_1RB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_70 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0RE0LB_1LC---_1RA0LF_1LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RF0RD_0LE0RB_1RC---_1LA0RF_1RE0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_71 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_1RE0LB_1LF---_1RA0LF_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RF0RD_1LE0RB_1RF---_1LA0RF_1RB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_72 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RC0LD_1RE0LB_1LF---_1RA0LF_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LC0RD_1LE0RB_1RF---_1LA0RF_1RB0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_73 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_1LB1LE_1LA1LC_1RC0RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LD0RC_1RB1RE_1RA1RC_1LC0LE_---0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_74 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE1LB_---0RA_1RB0LB_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RC_1LE1RB_---0LA_1LB0RB_0LE1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_75 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LB_---0RE_1RF1LB_0LE1RA_1LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RB_---0LE_1LF1RB_0RE1LA_1RG0LC") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_76 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LB_0RA0LE_1LB1RD_0LE1RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RB_0LA0RE_1RB1LD_0RE1LA_0LC---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_77 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LB_1LB0LE_0RA1RE_0LD1RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RB_1RB0RE_0LA1LE_0RD1LA_0LC---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_78 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF0LD_1LE1LD_1LC0RA_---1RA_1RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF0RD_1RE1RD_1RC0LA_---1LA_1LG1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_047_79 : ~halts (TM_from_str "1RB0RG_1LC0RG_0RE1LD_0RE0LB_1RF0LF_1LG---_1RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LG_0LE1RD_0LE0RB_1LF0RF_1RG---_1LA1LC") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_80 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LG0LD_1LE1RF_1RD0LB_0LE---_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RG0RD_1RE1LF_1LD0RB_0RE---_1LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_81 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LD0LC_0RE0LB_---1LF_1RA0RD_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1RD0RC_0LE0RB_---1RF_1LA0LD_1LA0LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_82 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_---0LE_0RC1LF_1RA1LA_1RF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_---0RE_0LC1RF_1LA1RA_1LF0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_83 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---1RC_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---1LC_1RG0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_84 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_1LE1RE_0RF1RG_---1RC_1LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_1RE1LE_0LF1LG_---1LC_1RG0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_85 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RG1LD_1LE1LA_0RF0LD_---1RE_1LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LG1RD_1RE1RA_0LF0RD_---1LE_1RE0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_86 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RG1LD_1LE1LA_0RF0LD_---1RE_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LG1RD_1RE1RA_0LF0RD_---1LE_1LE0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_87 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RG1LD_1LE1LA_1RF0LD_---0LA_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LG1RD_1RE1RA_1LF0RD_---0RA_1LE0LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_88 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LB_0RA0LE_1RF0LC_0RA1LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_0RD1RB_0LA0RE_1LF0RC_0LA1RA_---1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_89 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LD0LB_1RD0RE_0RA1RF_0LA0LF_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_1RD0RB_1LD0LE_0LA1LF_0RA0RF_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_90 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RD0LB_0LC0RE_1RF0RB_0RA1RE_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LD0RB_0RC0LE_1LF0LB_0LA1LE_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_91 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RD0LC_0LE0RF_1LC0LB_1RA0RF_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LD0RC_0RE0LF_1RC0RB_1LA0LF_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_92 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_0LB0RF_0RD0RA_0LC0RE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_0RB0LF_0LD0LA_0RC0LE_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_047_93 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_0RA0LB_0RF0LE_1LG---_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_0LA0RB_0LF0RE_1RG---_1LA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_94 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1LC_1LE0LB_0RF0RA_---1LG_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1RC_1RE0RB_0LF0LA_---1RG_1LE0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_95 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1LC_1LE0LB_1RF0RA_---0RA_1RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1RC_1RE0RB_1LF0LA_---0LA_1LE0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_047_96 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1LC_1LE0LB_1RF0RA_---0RA_1RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1RC_1RE0RB_1LF0LA_---0LA_1LF0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_97 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_0RF0RA_1LA0LC_---1LC_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LD0RB_0LF0LA_1RA0RC_---1RC_1LD1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_98 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_0RF0RA_1LA0LC_---1LG_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LD0RB_0LF0LA_1RA0RC_---1RG_1LD1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_047_99 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RF0RA_1LA0LC_---0RA_1RD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LD0RB_1LF0LA_1RA0RC_---0LA_1LD1LA") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
