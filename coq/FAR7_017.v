(* FAR7_017.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 17/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 10%uint63); (6%uint63, 22%uint63); (7%uint63, 23%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (37%uint63, 24%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (44%uint63, 31%uint63); (45%uint63, 32%uint63); (46%uint63, 33%uint63); (4%uint63, 11%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (47%uint63, 34%uint63); (47%uint63, 34%uint63); (4%uint63, 17%uint63); (4%uint63, 18%uint63); (4%uint63, 18%uint63); (40%uint63, 57%uint63); (41%uint63, 58%uint63); (42%uint63, 59%uint63); (43%uint63, 60%uint63); (14%uint63, 23%uint63); (15%uint63, 23%uint63); (16%uint63, 23%uint63); (19%uint63, 23%uint63); (20%uint63, 23%uint63); (48%uint63, 61%uint63); (49%uint63, 62%uint63); (50%uint63, 63%uint63); (50%uint63, 63%uint63); (21%uint63, 23%uint63); (21%uint63, 23%uint63); (4%uint63, 51%uint63); (4%uint63, 52%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (4%uint63, 28%uint63); (4%uint63, 29%uint63); (4%uint63, 30%uint63); (4%uint63, 53%uint63); (4%uint63, 54%uint63); (4%uint63, 55%uint63); (4%uint63, 55%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (38%uint63, 25%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63); (39%uint63, 56%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 12%uint63); (3%uint63, 13%uint63); (3%uint63, 17%uint63); (41%uint63, 18%uint63); (9%uint63, 38%uint63); (11%uint63, 39%uint63); (3%uint63, 21%uint63); (15%uint63, 40%uint63); (3%uint63, 23%uint63); (58%uint63, 7%uint63); (60%uint63, 8%uint63); (20%uint63, 42%uint63); (3%uint63, 26%uint63); (22%uint63, 43%uint63); (61%uint63, 10%uint63); (45%uint63, 44%uint63); (24%uint63, 46%uint63); (3%uint63, 29%uint63); (62%uint63, 14%uint63); (3%uint63, 30%uint63); (63%uint63, 16%uint63); (3%uint63, 35%uint63); (28%uint63, 55%uint63); (63%uint63, 19%uint63); (28%uint63, 55%uint63); (3%uint63, 35%uint63); (63%uint63, 25%uint63); (63%uint63, 27%uint63); (47%uint63, 52%uint63); (48%uint63, 53%uint63); (49%uint63, 54%uint63); (50%uint63, 56%uint63); (63%uint63, 27%uint63); (51%uint63, 57%uint63); (51%uint63, 57%uint63); (41%uint63, 31%uint63); (41%uint63, 32%uint63); (41%uint63, 33%uint63); (3%uint63, 17%uint63); (41%uint63, 34%uint63); (41%uint63, 36%uint63); (45%uint63, 44%uint63); (3%uint63, 17%uint63); (41%uint63, 37%uint63); (3%uint63, 17%uint63); (3%uint63, 17%uint63); (3%uint63, 17%uint63); (3%uint63, 17%uint63); (3%uint63, 17%uint63); (45%uint63, 44%uint63); (45%uint63, 44%uint63); (45%uint63, 44%uint63); (41%uint63, 37%uint63); (45%uint63, 44%uint63); (45%uint63, 44%uint63); (3%uint63, 13%uint63); (24%uint63, 46%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63); (3%uint63, 13%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (8%uint63, 21%uint63); (9%uint63, 21%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 49%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 40%uint63); (48%uint63, 21%uint63); (39%uint63, 21%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 41%uint63); (43%uint63, 21%uint63); (2%uint63, 42%uint63); (2%uint63, 42%uint63); (57%uint63, 21%uint63); (44%uint63, 21%uint63); (2%uint63, 38%uint63); (45%uint63, 21%uint63); (2%uint63, 38%uint63); (46%uint63, 21%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (43%uint63, 25%uint63); (45%uint63, 26%uint63); (47%uint63, 27%uint63); (49%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (2%uint63, 32%uint63); (2%uint63, 34%uint63); (55%uint63, 21%uint63); (2%uint63, 36%uint63); (57%uint63, 21%uint63); (2%uint63, 36%uint63); (57%uint63, 21%uint63); (2%uint63, 59%uint63); (2%uint63, 52%uint63); (2%uint63, 60%uint63); (2%uint63, 53%uint63); (2%uint63, 61%uint63); (2%uint63, 54%uint63); (2%uint63, 62%uint63); (2%uint63, 56%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (33%uint63, 21%uint63); (2%uint63, 50%uint63); (35%uint63, 21%uint63); (2%uint63, 50%uint63); (35%uint63, 21%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (46%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (36%uint63, 22%uint63); (37%uint63, 23%uint63); (38%uint63, 24%uint63); (39%uint63, 25%uint63); (40%uint63, 26%uint63); (41%uint63, 27%uint63); (42%uint63, 28%uint63); (43%uint63, 29%uint63); (43%uint63, 29%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 52%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (53%uint63, 21%uint63); (19%uint63, 21%uint63); (54%uint63, 21%uint63); (54%uint63, 21%uint63); (55%uint63, 21%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (2%uint63, 45%uint63); (2%uint63, 45%uint63); (2%uint63, 44%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 47%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (43%uint63, 27%uint63); (44%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (19%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (2%uint63, 58%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (48%uint63, 21%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (30%uint63, 21%uint63); (2%uint63, 42%uint63); (31%uint63, 21%uint63); (2%uint63, 42%uint63); (32%uint63, 21%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (57%uint63, 22%uint63); (58%uint63, 23%uint63); (59%uint63, 24%uint63); (60%uint63, 25%uint63); (61%uint63, 26%uint63); (62%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (2%uint63, 17%uint63); (2%uint63, 17%uint63); (39%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 54%uint63); (2%uint63, 50%uint63); (2%uint63, 55%uint63); (2%uint63, 51%uint63); (2%uint63, 56%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 56%uint63); (2%uint63, 53%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (30%uint63, 21%uint63); (31%uint63, 21%uint63); (31%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 37%uint63); (2%uint63, 38%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 61%uint63); (7%uint63, 63%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 63%uint63); (11%uint63, 63%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 63%uint63); (15%uint63, 63%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (44%uint63, 22%uint63); (46%uint63, 23%uint63); (48%uint63, 24%uint63); (50%uint63, 25%uint63); (51%uint63, 26%uint63); (53%uint63, 27%uint63); (55%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (2%uint63, 31%uint63); (38%uint63, 63%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (40%uint63, 63%uint63); (40%uint63, 63%uint63); (30%uint63, 63%uint63); (2%uint63, 49%uint63); (32%uint63, 63%uint63); (2%uint63, 49%uint63); (33%uint63, 63%uint63); (34%uint63, 63%uint63); (34%uint63, 63%uint63); (2%uint63, 59%uint63); (2%uint63, 37%uint63); (2%uint63, 60%uint63); (2%uint63, 39%uint63); (2%uint63, 62%uint63); (20%uint63, 63%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 41%uint63); (2%uint63, 62%uint63); (2%uint63, 42%uint63); (2%uint63, 62%uint63); (2%uint63, 43%uint63); (2%uint63, 62%uint63); (2%uint63, 43%uint63); (45%uint63, 63%uint63); (47%uint63, 63%uint63); (44%uint63, 22%uint63); (52%uint63, 63%uint63); (44%uint63, 22%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 34%uint63); (5%uint63, 33%uint63); (8%uint63, 34%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 42%uint63); (13%uint63, 43%uint63); (14%uint63, 44%uint63); (15%uint63, 34%uint63); (16%uint63, 34%uint63); (17%uint63, 34%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (21%uint63, 51%uint63); (23%uint63, 52%uint63); (24%uint63, 53%uint63); (22%uint63, 34%uint63); (6%uint63, 27%uint63); (25%uint63, 34%uint63); (26%uint63, 34%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 59%uint63); (29%uint63, 59%uint63); (26%uint63, 34%uint63); (32%uint63, 31%uint63); (45%uint63, 46%uint63); (7%uint63, 39%uint63); (32%uint63, 37%uint63); (35%uint63, 33%uint63); (40%uint63, 34%uint63); (38%uint63, 44%uint63); (45%uint63, 63%uint63); (47%uint63, 34%uint63); (41%uint63, 33%uint63); (6%uint63, 36%uint63); (50%uint63, 34%uint63); (32%uint63, 54%uint63); (32%uint63, 55%uint63); (32%uint63, 56%uint63); (7%uint63, 57%uint63); (45%uint63, 46%uint63); (6%uint63, 61%uint63); (49%uint63, 44%uint63); (62%uint63, 34%uint63); (6%uint63, 48%uint63); (32%uint63, 56%uint63); (32%uint63, 56%uint63); (32%uint63, 56%uint63); (45%uint63, 63%uint63); (45%uint63, 63%uint63); (45%uint63, 63%uint63); (58%uint63, 33%uint63); (50%uint63, 34%uint63); (32%uint63, 56%uint63); (26%uint63, 34%uint63); (60%uint63, 53%uint63); (6%uint63, 61%uint63); (45%uint63, 46%uint63)].

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RF_1RB0LE_1LB1RG_0RA0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LF_1LB0RE_1RB1LG_0LA0LE_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_01 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LA1RA_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RA1LA_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_02 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LC1RA_1RF1LE_0LD0LG_1RG---_0RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RC1LA_1LF1RE_0RD0RG_1LG---_0LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_03 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RG_1LE0RA_1LF0RF_0LA1LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0LG_1RE0LA_1RF0LF_0RA1RD_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_04 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD0RG_1LE0RA_1LF0RF_0LA1LD_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD0LG_1RE0LA_1RF0LF_0RA1RD_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_05 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD---_1LA1RE_1LB0RF_1RG1RD_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RD_0RD---_1RA1LE_1RB0LF_1LG1LD_0LA1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_06 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD---_1LA1RE_1LB0RF_1RG1RD_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD---_1RA1LE_1RB0LF_1LG1LD_0LA1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_1RD---_1LA1RE_1LB0RF_1RG0LB_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RD_1LD---_1RA1LE_1RB0LF_1LG0RB_0LA1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_08 : ~halts (TM_from_str "1RB0LD_0RC1LD_1RD---_1LA1RE_1LB0RF_1RG1RD_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RD_1LD---_1RA1LE_1RB0LF_1LG1LD_0LA1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_09 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LC1RD_1LB1LF_0LA1RC_0RA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RC1LD_1RB1RF_0RA1LC_0LA0LG_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_10 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LC1RD_1LB1LF_0LA1RF_0RA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RC1LD_1RB1RF_0RA1LF_0LA0LG_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD0RE_1LB1LF_0LA1RF_0RA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD0LE_1RB1RF_0RA1LF_0LA0LG_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_12 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD0RE_1LB1LF_0LA1RF_0RA1RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD0LE_1RB1RF_0RA1LF_0LA1LG_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RD_1LB1LF_0LA1RC_0RA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LD_1RB1RF_0RA1LC_0LA0LG_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RD_1LB1LF_0LA1RF_0RA0RG_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LD_1RB1RF_0RA1LF_0LA0LG_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_15 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1LA0RB_0RG0LA_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LF_1RA0LB_0LG0RA_0LD---_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_16 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1LA0RG_---0LA_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LF_1RA0LG_---0RA_0LD---_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_17 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1LA0RG_0LA0RB_0RD---_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LF_1RA0LG_0RA0LB_0LD---_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_18 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RF_1RE0LG_1RG0LC_1LB---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LF_1LE0RG_1LG0RC_1RB---_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_19 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RG_1LE0RA_1LA0RF_---0LB_1RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD1LG_1RE0LA_1RA0LF_---0RB_1LF1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_20 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LA0LE_0LA0RF_1RG0LA_1RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RA0RE_0RA0LF_1LG0RA_1LD1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_21 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LC_1LA1LE_0RA0RF_1RA1RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RC_1RA1RE_0LA0LF_1LA1LG_1LE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_22 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LD_1LA0LE_0RG0RF_1LE---_1RB1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RD_1RA0RE_0LG0LF_1RE---_1LB1LE") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_23 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LD_1LA1LE_0LD0LF_1RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RD_1RA1RE_0RD0RF_1LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_24 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LD_1LA1LE_1LB0LF_1RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RD_1RA1RE_1RB0RF_1LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_25 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LE_1LC0RF_1LA1LB_1RG---_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RE_1RC0LF_1RA1RB_1LG---_1LA1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_26 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1LE_1LA1LE_0RA0RF_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1RE_1RA1RE_0LA0LF_0RE1LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_27 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1LE_1LA1LE_0RA0RF_1RB1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1RE_1RA1RE_0LA0LF_1LB1LG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_28 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RE_1LA1LE_0RA0RF_0LE1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1LE_1RA1RE_0LA0LF_0RE1LG_0LF---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_29 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RE_1LA1LE_0RA0RF_0LE1RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1LE_1RA1RE_0LA0LF_0RE1LG_1RC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_30 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RE_1LA1LE_0RA0RF_1RB1RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1LE_1RA1RE_0LA0LF_1LB1LG_0LF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_31 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RE_1LA1LE_0RA0RF_1RB1RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD1LE_1RA1RE_0LA0LF_1LB1LG_1RC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_32 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RF_1LE0RB_0RF0LD_0RD1LG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0RD1LF_1RE0LB_0LF0RD_0LD1RG_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_33 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RG_1LE0RB_0LA1RF_0RD1LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0RD1LG_1RE0LB_0RA1LF_0LD1RA_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_34 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RG_1LE0RB_0LA1RF_1LA0LE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0RD1LG_1RE0LB_0RA1LF_1RA0RE_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_35 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RG_1LE0RB_0RF0LD_0LA1LF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0RD1LG_1RE0LB_0LF0RD_0RA1RF_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_36 : ~halts (TM_from_str "1RB0LD_0RC1RB_0RD0RA_1LE1RF_1LF0LC_1LA0RG_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0LD0LA_1RE1LF_1RF0RC_1RA0LG_---1LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_37 : ~halts (TM_from_str "1RB0LD_0RC1RB_0RD0RA_1LE1RF_1LF0LC_1LA1RG_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_0LD0LA_1RE1LF_1RF0RC_1RA1LG_---1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_38 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RA_1LA1LE_1RG1LF_0LC1LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LA_1RA1RE_1LG1RF_0RC1RC_---1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_39 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LF_0RE1LF_1RF---_1LC1RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RF_0LE1RF_1LF---_1RC1LG_1RD0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_40 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RD_1LF0RE_0RB---_0LA1RG_0RF0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LD_1RF0LE_0LB---_0RA1LG_0LF0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_41 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RD_1LF0RE_0RB---_0LA1RG_1RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LD_1RF0LE_0LB---_0RA1LG_1LB0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_42 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RF_1LE1LF_0LA0LB_0RA0RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LF_1RE1RF_0RA0RB_0LA0LG_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_43 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RG_1LE0LF_0LA0LB_1LE0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LG_1RE0RF_0RA0RB_1RE0LG_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_44 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA1LC_1LF1RA_---0LC_0RF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA1RC_1RF1LA_---0RC_0LF1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_45 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LE0RB_1LF0RD_0LA1LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RE0LB_1RF0LD_0RA1RA_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_46 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LE1LD_1LA0RF_0RA1RG_0RE1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD---_1RE1RD_1RA0LF_0LA1LG_0LE1LG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_47 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LD_1LA0LF_1RB1RF_0RE0RG_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0RD_1RA0RF_1LB1LF_0LE0LG_1RF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_48 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LD_1LA0LF_1RB1RF_0RE0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0RD_1RA0RF_1LB1LF_0LE0LG_1LF---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_49 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LD_1LA1LF_1RB0RG_0LD0LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0RD_1RA1RF_1LB0LG_0RD0RE_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_50 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0RB_1LA1LG_0RF---_1RG1LC_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0LB_1RA1RG_0LF---_1LG1RC_0LA1LF") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_51 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0RF_1LA1LF_0RA---_0LA0RG_1RA1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0LF_1RA1RF_0LA---_0RA0LG_1LA1LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_52 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1LF_1LA1LF_1RB1RG_0RA0RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1RF_1RA1RF_1LB1LG_0LA0LE_0LE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_53 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RF_1LA1LF_1RB1RG_0RA0RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LF_1RA1RF_1LB1LG_0LA0LE_0LE---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_54 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RF_1LA1LF_1RB1RG_0RA0RE_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LF_1RA1RF_1LB1LG_0LA0LE_1RC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_017_55 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD0RA_0LE0LG_1LA0RA_1RE---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD0LA_0RE0RG_1RA0LA_1LE---_0RA1RD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_56 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_0LA0LE_1LD0RF_1RC0RG_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LA_0RA0RE_1RD0LF_1LC0LG_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_57 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_0LA0LE_1LD0RF_1RC0RG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LA_0RA0RE_1RD0LF_1LC0LG_1RC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_58 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_0LA0LE_1LD0RF_1RC1RG_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LA_0RA0RE_1RD0LF_1LC1LG_1RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_59 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1LE_1LE0RB_1LC0LA_0RG0LE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD1RE_1RE0LB_1RC0RA_0LG0RE_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_60 : ~halts (TM_from_str "1RB0LD_0RC1RG_0RD1LF_1LE0RE_1RD1RC_1LA0LF_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LG_0LD1RF_1RE0LE_1LD1LC_1RA0RF_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_61 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1LC_1RE0LF_0LC---_0LG1LA_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1RC_1LE0RF_0RC---_0RG1RA_1LF0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_62 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RA1RE_1LA1LG_1RC1RF_0RE---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RB1RC_0LA1LE_1RA1RG_1LC1LF_0LE---_0LA0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_63 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RA1RE_1LA1LG_1RC1RF_0RE---_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RB1RC_0LA1LE_1RA1RG_1LC1LF_0LE---_0LB0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_64 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_1LE1LA_0RB1RC_0LA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RB1LC_0LF0RA_1RE1RA_0LB1LC_0RA0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_65 : ~halts (TM_from_str "1RB0LD_1LC---_0RD1RC_1RE0RF_0LA0LG_1RG1RB_1LE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC---_0LD1LC_1LE0LF_0RA0RG_1LG1LB_1RE0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_66 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_1LE0RB_1LF0RC_0LG1LF_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC---_1LE1LA_1RE0LB_1RF0LC_0RG1RF_0RA0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_67 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_0RE0RA_0LF0RG_0RB---_0LD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_0LE0LA_0RF0LG_0LB---_0RD1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_68 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_0RE0RA_0LF0RG_0RB---_0LF1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_0LE0LA_0RF0LG_0LB---_0RF1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_69 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_0RE0RA_0LF0RG_0RB---_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_0LE0LA_0RF0LG_0LB---_1RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_70 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_0RE0RA_0LF0RG_0RG---_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_0LE0LA_0RF0LG_0LG---_1RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_71 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_0RE0RA_0LF0RG_1LG---_1LC1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_0LE0LA_0RF0LG_1RG---_1RC1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_72 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_1RF1RE_---0RA_0RA0RG_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_1LF1LE_---0LA_0LA0LG_0RG0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_73 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RD1LB_1RF1RE_---0RA_1LD0RG_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RC_1LD1RB_1LF1LE_---0LA_1RD0LG_0RG0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_74 : ~halts (TM_from_str "1RB0LD_1LC0LD_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RD_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_75 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RA0LB_1RD1LE_0LF0RC_0RF1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RE_1LA0RB_1LD1RE_0RF0LC_0LF1LG_0LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_76 : ~halts (TM_from_str "1RB0LD_1LC0LF_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RF_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_77 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RA0LB_0RC1LE_0RF0LC_1RB1RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RF_1LA0RB_0LC1RE_0LF0RC_1LB1LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_78 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD1LB_0LB0RE_1RC1RF_1RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD1RB_0RB0LE_1LC1LF_1LG0LA_1RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_79 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RD0LB_1RF0RE_1RD---_1RA0LC_1LA1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LD0RB_1LF0LE_1LD---_1LA0RC_1RA1RC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_80 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA0RD_1RG0LE_1LF---_1LC0LB_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA0LD_1LG0RE_1RF---_1RC0RB_1LC0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_81 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_1RE0LB_1RA1RF_0RD1RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_1LE0RB_1LA1LF_0LD1LG_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_017_82 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD0LB_1RF0LE_1RG0LD_1RA---_1RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD0RB_1LF0RE_1LG0RD_1LA---_1LE0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_83 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_84 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_85 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF---_0RG0RF_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF---_0LG0LF_0RG1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_86 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_1RB1LE_0LC0RF_---1RG_0LG0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_1LB1RE_0RC0LF_---1LG_0RG0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_87 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_1RB1LE_0LC0RF_---1RG_0RF0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_1LB1RE_0RC0LF_---1LG_0LF0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_88 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_1RB1LE_0LC0RF_---1RG_1RD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_1LB1RE_0RC0LF_---1LG_1LD0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_89 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD1LD_0LE0RD_1RF0LG_0RA---_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RD1RD_0RE0LD_1LF0RG_0LA---_0RB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_90 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RF0RD_1RC1LE_0LD0LC_1RA1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LF0LD_1LC1RE_0RD0RC_1LA1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_91 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA1LF_1RG1RF_0LD1LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RC_1RA1RF_1LG1LF_0RD1RB_---1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_92 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LE1LD_1LB0LB_1RF0RA_0LC1RG_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RE1RD_1RB0RB_1LF0LA_0RC1LG_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_93 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_1LA1LB_0RA1RF_0RG1LG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LE1RD_1RA1RB_0LA1LF_0LG1RG_---0RC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_94 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RG1LD_0LE0RD_1RF0LG_0RA---_0LB1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LG1RD_0RE0LD_1LF0RG_0LA---_0RB1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_95 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RD_1LE0RB_0RC1LC_0LG1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA1LD_1RE0LB_0LC1RC_0RG1LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_017_96 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_0RE0LA_1LA1RD_1RB0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_0LE0RA_1RA1LD_1LB0LG_1LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_97 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0RC_1LE0LC_1LA0RB_1RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0LC_1RE0RC_1RA0LB_1LA0LG_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_98 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE1LA_1LA0LB_0LC0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE1RA_1RA0RB_0RC0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_017_99 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE1LA_1LA0LB_0LG0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE1RA_1RA0RB_0RG0LG_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
