(* FAR7_057.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 57/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 13%uint63); (22%uint63, 9%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (25%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (3%uint63, 14%uint63); (29%uint63, 37%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (4%uint63, 48%uint63); (5%uint63, 52%uint63); (6%uint63, 53%uint63); (7%uint63, 54%uint63); (8%uint63, 57%uint63); (10%uint63, 58%uint63); (11%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (22%uint63, 39%uint63); (22%uint63, 40%uint63); (22%uint63, 41%uint63); (22%uint63, 42%uint63); (22%uint63, 43%uint63); (22%uint63, 44%uint63); (22%uint63, 45%uint63); (22%uint63, 46%uint63); (22%uint63, 46%uint63); (3%uint63, 15%uint63); (3%uint63, 16%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (3%uint63, 20%uint63); (3%uint63, 21%uint63); (3%uint63, 21%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (3%uint63, 14%uint63); (55%uint63, 32%uint63); (47%uint63, 48%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63); (49%uint63, 48%uint63); (50%uint63, 48%uint63); (51%uint63, 48%uint63); (22%uint63, 41%uint63); (27%uint63, 35%uint63); (62%uint63, 48%uint63); (63%uint63, 48%uint63); (63%uint63, 48%uint63); (56%uint63, 54%uint63); (11%uint63, 59%uint63); (55%uint63, 32%uint63); (55%uint63, 32%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 26%uint63); (23%uint63, 10%uint63); (24%uint63, 11%uint63); (4%uint63, 43%uint63); (5%uint63, 44%uint63); (38%uint63, 16%uint63); (39%uint63, 17%uint63); (8%uint63, 45%uint63); (9%uint63, 46%uint63); (40%uint63, 18%uint63); (41%uint63, 19%uint63); (42%uint63, 20%uint63); (42%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (24%uint63, 27%uint63); (37%uint63, 26%uint63); (9%uint63, 56%uint63); (9%uint63, 58%uint63); (9%uint63, 59%uint63); (9%uint63, 60%uint63); (9%uint63, 60%uint63); (24%uint63, 28%uint63); (24%uint63, 29%uint63); (24%uint63, 30%uint63); (24%uint63, 31%uint63); (24%uint63, 31%uint63); (22%uint63, 47%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (48%uint63, 26%uint63); (49%uint63, 26%uint63); (50%uint63, 26%uint63); (51%uint63, 26%uint63); (25%uint63, 44%uint63); (22%uint63, 52%uint63); (22%uint63, 53%uint63); (22%uint63, 54%uint63); (22%uint63, 55%uint63); (32%uint63, 44%uint63); (33%uint63, 44%uint63); (34%uint63, 44%uint63); (35%uint63, 44%uint63); (57%uint63, 26%uint63); (22%uint63, 61%uint63); (62%uint63, 26%uint63); (63%uint63, 26%uint63); (63%uint63, 26%uint63); (36%uint63, 44%uint63); (22%uint63, 61%uint63); (22%uint63, 61%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (21%uint63, 6%uint63); (22%uint63, 7%uint63); (2%uint63, 38%uint63); (23%uint63, 10%uint63); (24%uint63, 11%uint63); (4%uint63, 43%uint63); (5%uint63, 44%uint63); (36%uint63, 16%uint63); (37%uint63, 17%uint63); (8%uint63, 45%uint63); (9%uint63, 46%uint63); (39%uint63, 18%uint63); (40%uint63, 19%uint63); (41%uint63, 20%uint63); (41%uint63, 20%uint63); (12%uint63, 46%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (15%uint63, 46%uint63); (15%uint63, 46%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (53%uint63, 26%uint63); (52%uint63, 61%uint63); (62%uint63, 31%uint63); (63%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (52%uint63, 61%uint63); (52%uint63, 61%uint63); (52%uint63, 61%uint63); (52%uint63, 61%uint63); (63%uint63, 34%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (42%uint63, 38%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63); (22%uint63, 51%uint63); (47%uint63, 38%uint63); (48%uint63, 38%uint63); (49%uint63, 38%uint63); (50%uint63, 38%uint63); (22%uint63, 55%uint63); (22%uint63, 56%uint63); (22%uint63, 57%uint63); (22%uint63, 58%uint63); (25%uint63, 44%uint63); (37%uint63, 17%uint63); (21%uint63, 6%uint63); (22%uint63, 58%uint63); (27%uint63, 44%uint63); (28%uint63, 44%uint63); (29%uint63, 44%uint63); (30%uint63, 44%uint63); (22%uint63, 58%uint63); (22%uint63, 58%uint63); (54%uint63, 38%uint63); (21%uint63, 6%uint63); (21%uint63, 6%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (33%uint63, 22%uint63); (35%uint63, 23%uint63); (37%uint63, 24%uint63); (39%uint63, 25%uint63); (41%uint63, 26%uint63); (43%uint63, 27%uint63); (44%uint63, 28%uint63); (45%uint63, 29%uint63); (45%uint63, 29%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (30%uint63, 21%uint63); (2%uint63, 56%uint63); (31%uint63, 21%uint63); (2%uint63, 58%uint63); (31%uint63, 21%uint63); (2%uint63, 60%uint63); (55%uint63, 21%uint63); (2%uint63, 62%uint63); (57%uint63, 21%uint63); (2%uint63, 63%uint63); (59%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (61%uint63, 21%uint63); (61%uint63, 21%uint63); (2%uint63, 38%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (19%uint63, 21%uint63); (2%uint63, 32%uint63); (48%uint63, 21%uint63); (2%uint63, 34%uint63); (49%uint63, 21%uint63); (2%uint63, 36%uint63); (50%uint63, 21%uint63); (2%uint63, 36%uint63); (51%uint63, 21%uint63); (52%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (10%uint63, 30%uint63); (45%uint63, 8%uint63); (4%uint63, 3%uint63); (46%uint63, 9%uint63); (4%uint63, 5%uint63); (47%uint63, 11%uint63); (23%uint63, 31%uint63); (24%uint63, 32%uint63); (4%uint63, 7%uint63); (25%uint63, 33%uint63); (51%uint63, 13%uint63); (26%uint63, 34%uint63); (53%uint63, 15%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (57%uint63, 16%uint63); (29%uint63, 37%uint63); (29%uint63, 37%uint63); (60%uint63, 18%uint63); (61%uint63, 19%uint63); (61%uint63, 19%uint63); (4%uint63, 12%uint63); (4%uint63, 14%uint63); (4%uint63, 17%uint63); (4%uint63, 20%uint63); (4%uint63, 21%uint63); (4%uint63, 22%uint63); (4%uint63, 22%uint63); (39%uint63, 38%uint63); (39%uint63, 54%uint63); (39%uint63, 55%uint63); (39%uint63, 58%uint63); (39%uint63, 58%uint63); (39%uint63, 58%uint63); (39%uint63, 58%uint63); (39%uint63, 58%uint63); (42%uint63, 40%uint63); (4%uint63, 41%uint63); (48%uint63, 44%uint63); (47%uint63, 52%uint63); (4%uint63, 43%uint63); (47%uint63, 52%uint63); (48%uint63, 50%uint63); (4%uint63, 5%uint63); (4%uint63, 5%uint63); (4%uint63, 5%uint63); (4%uint63, 49%uint63); (47%uint63, 52%uint63); (48%uint63, 56%uint63); (4%uint63, 5%uint63); (25%uint63, 33%uint63); (4%uint63, 5%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (48%uint63, 59%uint63); (4%uint63, 5%uint63); (42%uint63, 63%uint63); (48%uint63, 62%uint63); (4%uint63, 5%uint63); (4%uint63, 5%uint63); (48%uint63, 62%uint63); (48%uint63, 44%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (8%uint63, 22%uint63); (9%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (11%uint63, 24%uint63); (12%uint63, 25%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (14%uint63, 29%uint63); (4%uint63, 10%uint63); (4%uint63, 13%uint63); (16%uint63, 31%uint63); (4%uint63, 15%uint63); (18%uint63, 32%uint63); (4%uint63, 17%uint63); (19%uint63, 33%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 33%uint63); (30%uint63, 27%uint63); (39%uint63, 55%uint63); (40%uint63, 56%uint63); (41%uint63, 57%uint63); (42%uint63, 58%uint63); (12%uint63, 43%uint63); (30%uint63, 54%uint63); (4%uint63, 26%uint63); (42%uint63, 59%uint63); (4%uint63, 38%uint63); (42%uint63, 60%uint63); (42%uint63, 61%uint63); (42%uint63, 61%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (28%uint63, 23%uint63); (4%uint63, 50%uint63); (4%uint63, 51%uint63); (4%uint63, 52%uint63); (4%uint63, 53%uint63); (42%uint63, 58%uint63); (12%uint63, 43%uint63); (42%uint63, 58%uint63); (42%uint63, 58%uint63); (42%uint63, 58%uint63); (4%uint63, 44%uint63); (19%uint63, 33%uint63); (62%uint63, 23%uint63); (63%uint63, 23%uint63); (63%uint63, 23%uint63); (63%uint63, 23%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (30%uint63, 54%uint63); (4%uint63, 34%uint63); (4%uint63, 35%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (61%uint63, 5%uint63); (62%uint63, 6%uint63); (28%uint63, 7%uint63); (8%uint63, 54%uint63); (10%uint63, 55%uint63); (32%uint63, 9%uint63); (63%uint63, 12%uint63); (36%uint63, 11%uint63); (63%uint63, 13%uint63); (41%uint63, 14%uint63); (19%uint63, 56%uint63); (20%uint63, 58%uint63); (45%uint63, 15%uint63); (46%uint63, 16%uint63); (49%uint63, 17%uint63); (57%uint63, 18%uint63); (57%uint63, 18%uint63); (63%uint63, 21%uint63); (63%uint63, 22%uint63); (23%uint63, 58%uint63); (24%uint63, 58%uint63); (63%uint63, 27%uint63); (63%uint63, 29%uint63); (63%uint63, 42%uint63); (25%uint63, 55%uint63); (30%uint63, 58%uint63); (62%uint63, 26%uint63); (31%uint63, 58%uint63); (63%uint63, 35%uint63); (63%uint63, 35%uint63); (62%uint63, 33%uint63); (34%uint63, 55%uint63); (63%uint63, 43%uint63); (31%uint63, 58%uint63); (62%uint63, 37%uint63); (38%uint63, 55%uint63); (63%uint63, 52%uint63); (40%uint63, 55%uint63); (63%uint63, 53%uint63); (62%uint63, 39%uint63); (20%uint63, 60%uint63); (20%uint63, 60%uint63); (47%uint63, 55%uint63); (62%uint63, 44%uint63); (62%uint63, 48%uint63); (63%uint63, 59%uint63); (51%uint63, 55%uint63); (62%uint63, 50%uint63); (51%uint63, 55%uint63); (63%uint63, 59%uint63); (20%uint63, 60%uint63); (20%uint63, 60%uint63); (28%uint63, 7%uint63); (28%uint63, 7%uint63); (28%uint63, 7%uint63); (62%uint63, 50%uint63); (28%uint63, 7%uint63); (20%uint63, 60%uint63); (28%uint63, 7%uint63); (61%uint63, 5%uint63); (61%uint63, 5%uint63); (61%uint63, 5%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (27%uint63, 7%uint63); (10%uint63, 53%uint63); (4%uint63, 3%uint63); (12%uint63, 54%uint63); (4%uint63, 5%uint63); (29%uint63, 8%uint63); (34%uint63, 9%uint63); (36%uint63, 14%uint63); (4%uint63, 11%uint63); (19%uint63, 55%uint63); (4%uint63, 13%uint63); (20%uint63, 56%uint63); (41%uint63, 15%uint63); (44%uint63, 16%uint63); (46%uint63, 17%uint63); (52%uint63, 18%uint63); (52%uint63, 18%uint63); (4%uint63, 21%uint63); (4%uint63, 22%uint63); (23%uint63, 56%uint63); (25%uint63, 56%uint63); (4%uint63, 26%uint63); (39%uint63, 54%uint63); (4%uint63, 28%uint63); (30%uint63, 56%uint63); (4%uint63, 24%uint63); (31%uint63, 56%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (42%uint63, 54%uint63); (31%uint63, 56%uint63); (4%uint63, 37%uint63); (20%uint63, 60%uint63); (4%uint63, 38%uint63); (50%uint63, 54%uint63); (51%uint63, 54%uint63); (4%uint63, 35%uint63); (20%uint63, 61%uint63); (4%uint63, 43%uint63); (4%uint63, 40%uint63); (58%uint63, 54%uint63); (4%uint63, 45%uint63); (59%uint63, 54%uint63); (4%uint63, 47%uint63); (59%uint63, 54%uint63); (20%uint63, 62%uint63); (20%uint63, 63%uint63); (4%uint63, 48%uint63); (4%uint63, 49%uint63); (4%uint63, 47%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63); (20%uint63, 63%uint63); (4%uint63, 57%uint63); (4%uint63, 57%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63); (27%uint63, 7%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 22%uint63); (21%uint63, 3%uint63); (5%uint63, 37%uint63); (23%uint63, 6%uint63); (27%uint63, 7%uint63); (8%uint63, 42%uint63); (9%uint63, 44%uint63); (30%uint63, 10%uint63); (31%uint63, 11%uint63); (12%uint63, 49%uint63); (13%uint63, 51%uint63); (57%uint63, 14%uint63); (58%uint63, 15%uint63); (16%uint63, 51%uint63); (17%uint63, 51%uint63); (58%uint63, 18%uint63); (58%uint63, 19%uint63); (20%uint63, 51%uint63); (20%uint63, 51%uint63); (58%uint63, 19%uint63); (62%uint63, 24%uint63); (48%uint63, 35%uint63); (62%uint63, 28%uint63); (26%uint63, 37%uint63); (29%uint63, 44%uint63); (27%uint63, 25%uint63); (62%uint63, 34%uint63); (32%uint63, 37%uint63); (50%uint63, 36%uint63); (62%uint63, 38%uint63); (62%uint63, 39%uint63); (27%uint63, 33%uint63); (41%uint63, 44%uint63); (43%uint63, 37%uint63); (48%uint63, 35%uint63); (45%uint63, 51%uint63); (48%uint63, 35%uint63); (52%uint63, 37%uint63); (53%uint63, 37%uint63); (63%uint63, 51%uint63); (50%uint63, 40%uint63); (48%uint63, 35%uint63); (27%uint63, 46%uint63); (48%uint63, 35%uint63); (58%uint63, 54%uint63); (60%uint63, 44%uint63); (63%uint63, 51%uint63); (23%uint63, 6%uint63); (48%uint63, 35%uint63); (62%uint63, 39%uint63); (48%uint63, 35%uint63); (27%uint63, 55%uint63); (27%uint63, 56%uint63); (17%uint63, 51%uint63); (60%uint63, 44%uint63); (60%uint63, 44%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (63%uint63, 51%uint63); (50%uint63, 47%uint63); (17%uint63, 51%uint63); (62%uint63, 24%uint63); (58%uint63, 61%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 12%uint63); (30%uint63, 13%uint63); (31%uint63, 14%uint63); (32%uint63, 17%uint63); (33%uint63, 18%uint63); (34%uint63, 21%uint63); (35%uint63, 22%uint63); (36%uint63, 23%uint63); (37%uint63, 25%uint63); (38%uint63, 27%uint63); (38%uint63, 27%uint63); (4%uint63, 40%uint63); (39%uint63, 15%uint63); (41%uint63, 16%uint63); (5%uint63, 44%uint63); (6%uint63, 45%uint63); (42%uint63, 19%uint63); (43%uint63, 20%uint63); (7%uint63, 45%uint63); (8%uint63, 45%uint63); (43%uint63, 24%uint63); (43%uint63, 26%uint63); (43%uint63, 28%uint63); (9%uint63, 45%uint63); (43%uint63, 29%uint63); (10%uint63, 45%uint63); (43%uint63, 29%uint63); (11%uint63, 45%uint63); (11%uint63, 45%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (47%uint63, 14%uint63); (4%uint63, 40%uint63); (49%uint63, 14%uint63); (55%uint63, 14%uint63); (56%uint63, 14%uint63); (4%uint63, 40%uint63); (4%uint63, 40%uint63); (34%uint63, 21%uint63); (30%uint63, 13%uint63); (34%uint63, 21%uint63); (30%uint63, 13%uint63); (54%uint63, 45%uint63); (61%uint63, 45%uint63); (61%uint63, 45%uint63); (61%uint63, 45%uint63); (36%uint63, 23%uint63); (30%uint63, 13%uint63); (30%uint63, 13%uint63); (34%uint63, 21%uint63); (30%uint63, 13%uint63); (34%uint63, 21%uint63); (30%uint63, 13%uint63); (36%uint63, 23%uint63); (30%uint63, 13%uint63); (46%uint63, 45%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (60%uint63, 3%uint63); (17%uint63, 7%uint63); (12%uint63, 47%uint63); (61%uint63, 6%uint63); (30%uint63, 8%uint63); (13%uint63, 47%uint63); (14%uint63, 47%uint63); (31%uint63, 19%uint63); (32%uint63, 20%uint63); (34%uint63, 21%uint63); (61%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 11%uint63); (44%uint63, 33%uint63); (18%uint63, 47%uint63); (62%uint63, 29%uint63); (61%uint63, 15%uint63); (55%uint63, 47%uint63); (57%uint63, 47%uint63); (58%uint63, 47%uint63); (35%uint63, 47%uint63); (36%uint63, 47%uint63); (37%uint63, 47%uint63); (38%uint63, 47%uint63); (49%uint63, 45%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (30%uint63, 16%uint63); (63%uint63, 40%uint63); (63%uint63, 41%uint63); (63%uint63, 42%uint63); (59%uint63, 47%uint63); (63%uint63, 43%uint63); (61%uint63, 26%uint63); (61%uint63, 27%uint63); (61%uint63, 28%uint63); (61%uint63, 28%uint63); (38%uint63, 47%uint63); (30%uint63, 22%uint63); (30%uint63, 23%uint63); (30%uint63, 24%uint63); (30%uint63, 25%uint63); (63%uint63, 48%uint63); (59%uint63, 47%uint63); (59%uint63, 47%uint63); (12%uint63, 47%uint63); (30%uint63, 39%uint63); (63%uint63, 51%uint63); (63%uint63, 51%uint63); (30%uint63, 39%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (61%uint63, 52%uint63); (34%uint63, 21%uint63); (61%uint63, 53%uint63); (61%uint63, 54%uint63); (61%uint63, 56%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63); (60%uint63, 3%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (2%uint63, 3%uint63); (18%uint63, 7%uint63); (2%uint63, 6%uint63); (9%uint63, 45%uint63); (33%uint63, 8%uint63); (11%uint63, 45%uint63); (12%uint63, 45%uint63); (2%uint63, 10%uint63); (34%uint63, 19%uint63); (2%uint63, 13%uint63); (2%uint63, 14%uint63); (35%uint63, 23%uint63); (36%uint63, 24%uint63); (40%uint63, 38%uint63); (2%uint63, 15%uint63); (16%uint63, 45%uint63); (2%uint63, 37%uint63); (50%uint63, 45%uint63); (48%uint63, 46%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (51%uint63, 45%uint63); (52%uint63, 45%uint63); (2%uint63, 20%uint63); (2%uint63, 21%uint63); (2%uint63, 22%uint63); (2%uint63, 22%uint63); (25%uint63, 45%uint63); (26%uint63, 45%uint63); (27%uint63, 45%uint63); (28%uint63, 45%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (33%uint63, 17%uint63); (53%uint63, 45%uint63); (33%uint63, 29%uint63); (2%uint63, 54%uint63); (33%uint63, 30%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (28%uint63, 45%uint63); (9%uint63, 61%uint63); (60%uint63, 45%uint63); (60%uint63, 45%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (33%uint63, 44%uint63); (36%uint63, 24%uint63); (36%uint63, 24%uint63); (36%uint63, 24%uint63); (36%uint63, 24%uint63); (33%uint63, 44%uint63); (2%uint63, 58%uint63); (9%uint63, 61%uint63); (18%uint63, 7%uint63); (18%uint63, 7%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD---_1LE1LA_1LF0LF_1RA0LD_0RF1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_0LD---_1RE1RA_1RF0RF_1LA0RD_0LF1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RC_0LA1RE_0LF1LA_0RB0LA_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LC_0RA1LE_0RF1RA_0LB0RA_---0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LA_1LA0LA_1LD0RF_0RB0LE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RA_1RA0RA_1RD0LF_0LB0RE_---1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LG_1LD0RA_0LF0RC_0LA0RF_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RG_1RD0LA_0RF0LC_0RA0LF_1RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RF_1RE0LA_1LA0LA_0RD1RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1LF_1LE0RA_1RA0RA_0LD1LC_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RF_1RE0LA_1LA0LA_0RD1RC_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1LF_1LE0RA_1RA0RA_0LD1LC_---1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_06 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0LA_1LA0RF_0LA0LD_0RC1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD0RA_1RA0LF_0RA0RD_0LC1LG_0LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_07 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0LF_1LA0RG_0LA0LD_0RE---_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD0RF_1RA0LG_0RA0RD_0LE---_0LC1LF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_08 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RF_0LA0RB_1LF0LD_1LB0RG_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LF_0RA0LB_1RF0RD_1RB0LG_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_09 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0LD_1LC1LB_0RF0LF_1RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0RD_1RC1RB_0LF0RF_1LA1LG_0LA---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_10 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0LF_0LE1RG_1RF0RD_1LC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0RF_0RE1LG_1LF0LD_1RC1RB_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_11 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0LF_0RE1RG_1RF0RD_1LC1LB_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0RF_0LE1LG_1LF0LD_1RC1RB_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0LE_1LC1RG_0RB0LF_1LD0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0RE_1RC1LG_0LB0RF_1RD0LA_---0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD0RG_1RE0RD_1LF1LC_0LA0LF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LD_1LD0LG_1LE0LD_1RF1RC_0RA0RF_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD---_0LE0RA_0LG0RF_1RG0LB_1LA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD---_0RE0LA_0RG0LF_1LG0RB_1RA1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LD_1LE---_1LG0LF_1RG0RB_1LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0RD_1RE---_1RG0RF_1LG0LB_1RA0LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_16 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LE_1LA0RB_1LC1LD_0RG1LG_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0RE_1RA0LB_1RC1RD_0LG1RG_---0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_17 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RA_1LA1LD_0LD1LF_0RG0RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0LA_1RA1RD_0RD1RF_0LG0LB_---0RA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_18 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RA_1LA1LD_0LD1LF_1RG0RB_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0LA_1RA1RD_0RD1RF_1LG0LB_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_19 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA0RC_1LF0LD_1RG0LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA0LC_1RF0RD_1LG0RA_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_20 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0LC_1LA1LF_0LF0RE_1RB0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD0RC_1RA1RF_0RF0LE_1LB0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_21 : ~halts (TM_from_str "1RB1LE_1LB0LC_1LD0LE_1LA---_1RF1LA_0RF0RG_0RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0RC_1RD0RE_1RA---_1LF1RA_0LF0LG_0LB1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_22 : ~halts (TM_from_str "1RB1LE_1LB0LC_1LD0LE_1RA---_1RF1LA_0RF0RG_0RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0RC_1RD0RE_1LA---_1LF1RA_0LF0LG_0LB1RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_23 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LE_1RA1LF_1RF1LA_0RF1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RE_1LA1RF_1LF1RA_0LF1LG_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_24 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LE_1RA1RC_1RF1LA_0RF0RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RE_1LA1LC_1LF1RA_0LF0LG_---1RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_25 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LE_1RA1RC_1RF1LA_0RF1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RE_1LA1LC_1LF1RA_0LF1LG_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_26 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LG1RD_1LA0RF_0LA0LD_1RC0LG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RB0LC_0RG1LD_1RA0LF_0RA0RD_1LC0RG_1LA---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_27 : ~halts (TM_from_str "1RB1LE_1LC0LA_1LA0LD_1LB0RD_1RF0RE_---0RG_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RA_1RA0RD_1RB0LD_1LF0LE_---0LG_1LD0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_28 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD1LB_0RE0RA_1RF0RG_---0LE_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD1RB_0LE0LA_1LF0LG_---0RE_1RC1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_29 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD1LB_0RF0RA_1RE0LF_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD1RB_0LF0LA_1LE0RF_---0LG_1RC1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_30 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD1LB_0RF1RE_1RE0RA_---0RG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD1RB_0LF1LE_1LE0LA_---0LG_1RE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_31 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RE0LD_1LB0LG_0LA0RF_---1RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RD_1LE0RD_1RB0RG_0RA0LF_---1LG_1LA1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_32 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RD1LB_0RF0RA_1RD1LB_---0RG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RE_1LD1RB_0LF0LA_1LD1RB_---0LG_1RE1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_33 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_0LA1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_0RA1LE_0LD0LB_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_34 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_0LB1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_0RB1LE_0LD0LB_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_35 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_0LC1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_0RC1LE_0LD0LB_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_36 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_1LA1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_1RA1LE_0LD0LB_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_37 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_1RF1RE_0RD0RB_0RA0RG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_1LF1LE_0LD0LB_0LA0LG_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_38 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RD0LB_1RF1RE_0RD0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LD0RB_1LF1LE_0LD0LB_0LA0LG_1LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_39 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD0LB_1RF1RE_0RD0RB_0RA---_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD0RB_1LF1LE_0LD0LB_0LA---_0LA0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_40 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_0LB1LD_1RF0RC_0RG1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_0RB1RD_1LF0LC_0LG1LE_---0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_41 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_0LB1LD_1RF0RC_1RG1RE_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_0RB1RD_1LF0LC_1LG1LE_---0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_42 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LB_1LA0RF_0LD0LA_1RG1RE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RB_1RA0LF_0RD0RA_1LG1LE_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_43 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LB_1LA1LG_0RF0RC_---0RG_0LD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RB_1RA1RG_0LF0LC_---0LG_0RD1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_44 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1LA0LB_0RF0RC_---0RG_0LD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_1RA0RB_0LF0LC_---0LG_0RD1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_45 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1RE0LB_0RB1RF_0RD1RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_1LE0RB_0LB1LF_0LD1LG_1LD---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_46 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1RE0LB_1RB1RF_0RD0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_1LE0RB_1LB1LF_0LD0LG_0LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_47 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LE1LG_0RF1RC_---1RA_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE0RD_1RE1RG_0LF1LC_---1LA_0RB1RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_48 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE1LD_1RB0LA_0LC0RF_---1RG_0LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE1RD_1LB0RA_0RC0LF_---1LG_0RG0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_49 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE1LD_1RB0LA_0LC0RF_---1RG_0RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE1RD_1LB0RA_0RC0LF_---1LG_0LF0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_50 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE1LD_1RB0LA_0LC0RF_---1RG_1RA0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE1RD_1LB0RA_0RC0LF_---1LG_1LA0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_51 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RF0LD_1LE1LA_0LB0RC_0RG0RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LF0RD_1RE1RA_0RB0LC_0LG0LF_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_52 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RE_1RF0LC_0RG1RA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LE_1LF0RC_0LG1LA_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_53 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1LC1RA_1RF0LC_0RG0RF_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_1RC1LA_1LF0RC_0LG0LF_---1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_54 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1LC1RA_1RF0LC_1RG0RF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_1RC1LA_1LF0RC_1LG0LF_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_55 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1LF1RA_1RF0LC_0RG0RF_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_1RF1LA_1LF0RC_0LG0LF_---1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_56 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LF1LD_1LA0LC_1RG0RF_0RA1LB_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RF1RD_1RA0RC_1LG0LF_0LA1RB_---0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_57 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RG0LD_1LA1LD_1LF0RF_0LD0RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_0LG0RD_1RA1RD_1RF0LF_0RD0LC_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_58 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LB_0RA0LA_1RF1LC_---1RG_1RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD0RB_0LA0RA_1LF1RC_---1LG_1LD0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_59 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LB_1LE0LA_1RF0LD_---1RG_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD0RB_1RE0RA_1LF0RD_---1LG_0LC0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_60 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LD_1LE0LB_1RF1RG_---0RA_0RD0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RD_1RE0RB_1LF1LG_---0LA_0LD0RC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_61 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA1LD_0LB0RG_1RF1LA_---0RG_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA1RD_0RB0LG_1LF1RA_---0LG_0RA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_62 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RD0LC_1LA1RG_0LF1RF_1RA1LB_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LE_1LD0RC_1RA1LG_0RF1LF_1LA1RB_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_63 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_1RC0RD_1LA0LB_0RG0LD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_1LC0LD_1RA0RB_0LG0RD_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_64 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1RD_---0LA_0LB0LA_0RG1RA_0RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1LD_---0RA_0RB0RA_0LG1LA_0LA0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_65 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE0LD_0LB0RA_0LF1LC_1RG0LE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE0RD_0RB0LA_0RF1RC_1LG0RE_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_66 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE1RD_0LG0RC_1LA0LA_0RG1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE1LD_0RG0LC_1RA0RA_0LG1LA_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_67 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RG0LD_1LE1RB_1LF0LB_1RB0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LG0RD_1RE1LB_1RF0RB_1LB0LC_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_68 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LD1LD_1RE1LB_0LA0RF_---1RA_1RF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RD1RD_1LE1RB_0RA0LF_---1LA_1LF1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_69 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1LB_1RE0LA_1RF0LG_---1RC_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD1RB_1LE0RA_1LF0RG_---1LC_1LA0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_70 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RG0LD_1LA0RE_1RF0LA_---0RG_0RD0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LG0RD_1RA0LE_1LF0RA_---0LG_0LD0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_71 : ~halts (TM_from_str "1RB1LE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_0RE1LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_72 : ~halts (TM_from_str "1RB1LE_1LC1LE_1RD0LB_0RA1RC_0RC0RF_1RD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1RE_1LD0RB_0LA1LC_0LC0LF_1LD1LG_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_73 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA0RD_0RG1RE_1LB1RC_0LB0LE_---1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA0LD_0LG1LE_1RB1LC_0RB0RE_---1RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_74 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LE1LD_1LB0RF_1LA1LC_0RG1RD_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RE1RD_1RB0LF_1RA1RC_0LG1LD_---1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_75 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LE1LD_1LB0RF_1LA1LC_1RG1RD_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RE1RD_1RB0LF_1RA1RC_1LG1LD_---1LA") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_76 : ~halts (TM_from_str "1RB1LE_1LC1RC_---0LD_1RE1LG_1RF0RE_1RA0LF_1LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LC_---0RD_1LE1RG_1LF0LE_1LA0RF_1RA1RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_77 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0LD0RA_0RF0LB_---1RG_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0RD0LA_0LF0RB_---1LG_0LF0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_78 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD0LD_1LA0RG_0RF0RG_---0LC_0LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD0RD_1RA0LG_0LF0LG_---0RC_0RB0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_79 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LD_1RE1LB_1LA0RG_1RD0RF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RD_1LE1RB_1RA0LG_1LD0LF_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_80 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LD_0RB0LA_0LC0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RD_0LB0RA_0RC0LG_1LD1LE_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_81 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RG_1RE1RC_1LF0RC_0LA0LE_0RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1LG_1LE1LC_1RF0LC_0RA0RE_0LF0LB") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_82 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RB_1LE0LA_1RC0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LB_1RE0RA_1LC0LF_1LE1RG_0RF0RE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_83 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RF_0RE1LB_1LC1LA_1RG0RF_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LF_0LE1RB_1RC1RA_1LG0LF_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_84 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LB1LD_0RB0LA_1RA1RF_1RD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RB1RD_0LB0RA_1LA1LF_1LD1LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_85 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LB1LD_0RB0LA_1RF0RA_1RD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RB1RD_0LB0RA_1LF0LA_1LD1LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_86 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LB1LD_0RB0LA_1RF1RF_1RD1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RB1RD_0LB0RA_1LF1LF_1LD1LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_87 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LF_---1RA_1LA1LF_1RG1LA_0RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RF_---1LA_1RA1RF_1LG1RA_0LG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_88 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LF_---1RA_1RD1LF_1RG1LA_0RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RF_---1LA_1LD1RF_1LG1RA_0LG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_89 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LF_---1RA_1RE1LF_1RG1LA_0RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RF_---1LA_1LE1RF_1LG1RA_0LG0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_90 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB0RE_0LA0LC_0RD0RF_0LD0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB0LE_0RA0RC_0LD0LF_0RD0LG_1LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_057_91 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RA_1RC0LA_1RF1RG_0RB0RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LA_1LC0RA_1LF1LG_0LB0LE_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_92 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LA0RC_1LB0LC_1RG1LA_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0LF_1RA0LC_1RB0RC_1LG1RA_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_057_93 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LA0RC_1LB0LC_1RG1RD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0LF_1RA0LC_1RB0RC_1LG1LD_---0LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_94 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD1LB_1RE---_1LB0RG_0LG0LB_0RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RF_0LD1RB_1LE---_1RB0LG_0RG0RB_0LA0RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_95 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1RE_1LA0RB_0RF0LD_0LG1RA_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD1LE_1RA0LB_0LF0RD_0RG1LA_---1LC") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_057_96 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RE_1LA0RF_0RG0LD_1RC0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LE_1RA0LF_0LG0RD_1LC0RC_---1LA") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_97 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RE_1LE0LG_0LA1RF_---1LG_1LB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LE_1RE0RG_0RA1LF_---1RG_1RB0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_98 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RF_1LE0LF_0LA0LB_0LG---_0RE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LF_1RE0RF_0RA0RB_0RG---_0LE0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_057_99 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD0RF_1LE0LF_0LA0LB_0LG---_1RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD0LF_1RE0RF_0RA0RB_0RG---_1LB0LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
