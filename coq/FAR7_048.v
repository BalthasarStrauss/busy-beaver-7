(* FAR7_048.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 48/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (31%uint63, 22%uint63); (36%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 56%uint63); (2%uint63, 45%uint63); (2%uint63, 58%uint63); (19%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 46%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (30%uint63, 21%uint63); (32%uint63, 21%uint63); (34%uint63, 21%uint63); (35%uint63, 21%uint63); (37%uint63, 21%uint63); (38%uint63, 21%uint63); (38%uint63, 21%uint63); (2%uint63, 53%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (52%uint63, 21%uint63); (2%uint63, 54%uint63); (57%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 33%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (43%uint63, 25%uint63); (45%uint63, 26%uint63); (47%uint63, 27%uint63); (48%uint63, 28%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63); (60%uint63, 21%uint63); (2%uint63, 30%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (2%uint63, 32%uint63); (2%uint63, 33%uint63); (2%uint63, 33%uint63); (2%uint63, 52%uint63); (2%uint63, 59%uint63); (2%uint63, 53%uint63); (2%uint63, 61%uint63); (2%uint63, 54%uint63); (2%uint63, 63%uint63); (2%uint63, 55%uint63); (2%uint63, 63%uint63); (2%uint63, 56%uint63); (19%uint63, 21%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (2%uint63, 58%uint63); (2%uint63, 63%uint63); (38%uint63, 21%uint63); (40%uint63, 21%uint63); (42%uint63, 21%uint63); (44%uint63, 21%uint63); (49%uint63, 21%uint63); (51%uint63, 21%uint63); (51%uint63, 21%uint63); (31%uint63, 21%uint63); (2%uint63, 46%uint63); (34%uint63, 21%uint63); (2%uint63, 46%uint63); (35%uint63, 21%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (38%uint63, 22%uint63); (44%uint63, 23%uint63); (46%uint63, 24%uint63); (48%uint63, 25%uint63); (50%uint63, 26%uint63); (52%uint63, 27%uint63); (54%uint63, 28%uint63); (56%uint63, 29%uint63); (56%uint63, 29%uint63); (36%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 51%uint63); (41%uint63, 21%uint63); (42%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 39%uint63); (42%uint63, 21%uint63); (2%uint63, 59%uint63); (32%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 49%uint63); (2%uint63, 30%uint63); (2%uint63, 60%uint63); (2%uint63, 31%uint63); (2%uint63, 61%uint63); (35%uint63, 21%uint63); (2%uint63, 62%uint63); (35%uint63, 21%uint63); (2%uint63, 63%uint63); (19%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 33%uint63); (2%uint63, 63%uint63); (2%uint63, 34%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (2%uint63, 37%uint63); (43%uint63, 21%uint63); (45%uint63, 21%uint63); (53%uint63, 21%uint63); (55%uint63, 21%uint63); (57%uint63, 21%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (40%uint63, 24%uint63); (42%uint63, 25%uint63); (48%uint63, 26%uint63); (49%uint63, 27%uint63); (50%uint63, 28%uint63); (51%uint63, 29%uint63); (51%uint63, 29%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 30%uint63); (19%uint63, 21%uint63); (2%uint63, 31%uint63); (2%uint63, 32%uint63); (2%uint63, 53%uint63); (2%uint63, 33%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (2%uint63, 34%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (2%uint63, 36%uint63); (2%uint63, 38%uint63); (59%uint63, 21%uint63); (2%uint63, 38%uint63); (61%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (63%uint63, 21%uint63); (2%uint63, 60%uint63); (52%uint63, 21%uint63); (2%uint63, 62%uint63); (54%uint63, 21%uint63); (2%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (39%uint63, 22%uint63); (40%uint63, 23%uint63); (41%uint63, 24%uint63); (42%uint63, 25%uint63); (43%uint63, 26%uint63); (44%uint63, 27%uint63); (45%uint63, 28%uint63); (46%uint63, 29%uint63); (46%uint63, 29%uint63); (31%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 47%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (48%uint63, 21%uint63); (2%uint63, 30%uint63); (2%uint63, 59%uint63); (2%uint63, 59%uint63); (57%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (60%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 36%uint63); (19%uint63, 21%uint63); (2%uint63, 37%uint63); (49%uint63, 21%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (31%uint63, 22%uint63); (32%uint63, 23%uint63); (33%uint63, 24%uint63); (34%uint63, 25%uint63); (35%uint63, 26%uint63); (36%uint63, 27%uint63); (37%uint63, 28%uint63); (38%uint63, 29%uint63); (38%uint63, 29%uint63); (19%uint63, 21%uint63); (2%uint63, 49%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (2%uint63, 53%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 56%uint63); (48%uint63, 21%uint63); (2%uint63, 58%uint63); (50%uint63, 21%uint63); (50%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 62%uint63); (2%uint63, 30%uint63); (40%uint63, 21%uint63); (2%uint63, 30%uint63); (43%uint63, 21%uint63); (44%uint63, 21%uint63); (45%uint63, 21%uint63); (46%uint63, 21%uint63); (47%uint63, 21%uint63); (47%uint63, 21%uint63); (2%uint63, 39%uint63); (57%uint63, 21%uint63); (2%uint63, 41%uint63); (59%uint63, 21%uint63); (2%uint63, 42%uint63); (61%uint63, 21%uint63); (2%uint63, 42%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 47%uint63); (7%uint63, 48%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 50%uint63); (11%uint63, 51%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (14%uint63, 52%uint63); (16%uint63, 53%uint63); (4%uint63, 15%uint63); (18%uint63, 54%uint63); (4%uint63, 17%uint63); (19%uint63, 55%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (19%uint63, 55%uint63); (61%uint63, 22%uint63); (62%uint63, 23%uint63); (62%uint63, 24%uint63); (62%uint63, 25%uint63); (62%uint63, 26%uint63); (62%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (4%uint63, 42%uint63); (49%uint63, 48%uint63); (56%uint63, 48%uint63); (57%uint63, 48%uint63); (58%uint63, 48%uint63); (59%uint63, 48%uint63); (60%uint63, 48%uint63); (60%uint63, 48%uint63); (4%uint63, 43%uint63); (4%uint63, 44%uint63); (4%uint63, 44%uint63); (19%uint63, 55%uint63); (45%uint63, 53%uint63); (46%uint63, 53%uint63); (46%uint63, 53%uint63); (4%uint63, 41%uint63); (4%uint63, 41%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (4%uint63, 63%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (61%uint63, 22%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 63%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (30%uint63, 51%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 59%uint63); (7%uint63, 60%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (4%uint63, 14%uint63); (4%uint63, 15%uint63); (8%uint63, 61%uint63); (9%uint63, 62%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (12%uint63, 63%uint63); (13%uint63, 63%uint63); (4%uint63, 20%uint63); (4%uint63, 20%uint63); (16%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (51%uint63, 22%uint63); (53%uint63, 23%uint63); (54%uint63, 24%uint63); (55%uint63, 25%uint63); (57%uint63, 26%uint63); (57%uint63, 27%uint63); (57%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (52%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (45%uint63, 62%uint63); (47%uint63, 62%uint63); (49%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (4%uint63, 56%uint63); (4%uint63, 56%uint63); (42%uint63, 63%uint63); (4%uint63, 44%uint63); (43%uint63, 63%uint63); (4%uint63, 46%uint63); (43%uint63, 63%uint63); (4%uint63, 48%uint63); (4%uint63, 48%uint63); (4%uint63, 30%uint63); (4%uint63, 37%uint63); (4%uint63, 31%uint63); (4%uint63, 32%uint63); (4%uint63, 33%uint63); (17%uint63, 63%uint63); (4%uint63, 34%uint63); (4%uint63, 38%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63); (51%uint63, 22%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (37%uint63, 22%uint63); (39%uint63, 23%uint63); (41%uint63, 24%uint63); (43%uint63, 25%uint63); (44%uint63, 26%uint63); (46%uint63, 27%uint63); (48%uint63, 28%uint63); (52%uint63, 29%uint63); (52%uint63, 29%uint63); (2%uint63, 31%uint63); (54%uint63, 21%uint63); (2%uint63, 33%uint63); (59%uint63, 21%uint63); (2%uint63, 35%uint63); (59%uint63, 21%uint63); (2%uint63, 35%uint63); (2%uint63, 53%uint63); (2%uint63, 50%uint63); (2%uint63, 56%uint63); (2%uint63, 55%uint63); (2%uint63, 60%uint63); (19%uint63, 21%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 57%uint63); (2%uint63, 62%uint63); (2%uint63, 58%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (30%uint63, 21%uint63); (2%uint63, 63%uint63); (2%uint63, 62%uint63); (38%uint63, 21%uint63); (2%uint63, 42%uint63); (32%uint63, 21%uint63); (40%uint63, 21%uint63); (34%uint63, 21%uint63); (36%uint63, 21%uint63); (2%uint63, 42%uint63); (45%uint63, 21%uint63); (47%uint63, 21%uint63); (49%uint63, 21%uint63); (36%uint63, 21%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (21%uint63, 35%uint63); (22%uint63, 36%uint63); (23%uint63, 37%uint63); (24%uint63, 48%uint63); (25%uint63, 53%uint63); (26%uint63, 53%uint63); (27%uint63, 53%uint63); (28%uint63, 53%uint63); (29%uint63, 53%uint63); (29%uint63, 53%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (55%uint63, 53%uint63); (56%uint63, 53%uint63); (57%uint63, 53%uint63); (57%uint63, 53%uint63); (57%uint63, 53%uint63); (12%uint63, 38%uint63); (12%uint63, 40%uint63); (12%uint63, 42%uint63); (13%uint63, 39%uint63); (14%uint63, 44%uint63); (13%uint63, 41%uint63); (14%uint63, 45%uint63); (13%uint63, 43%uint63); (14%uint63, 46%uint63); (30%uint63, 5%uint63); (31%uint63, 5%uint63); (32%uint63, 5%uint63); (14%uint63, 49%uint63); (12%uint63, 50%uint63); (33%uint63, 5%uint63); (13%uint63, 47%uint63); (14%uint63, 54%uint63); (13%uint63, 51%uint63); (12%uint63, 52%uint63); (34%uint63, 5%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (21%uint63, 35%uint63); (13%uint63, 62%uint63); (13%uint63, 63%uint63); (13%uint63, 63%uint63); (34%uint63, 5%uint63); (14%uint63, 61%uint63); (14%uint63, 61%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 59%uint63); (8%uint63, 60%uint63); (2%uint63, 7%uint63); (10%uint63, 61%uint63); (2%uint63, 9%uint63); (11%uint63, 62%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 63%uint63); (13%uint63, 63%uint63); (18%uint63, 63%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (20%uint63, 63%uint63); (2%uint63, 19%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 45%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (11%uint63, 62%uint63); (2%uint63, 53%uint63); (11%uint63, 62%uint63); (2%uint63, 53%uint63); (11%uint63, 62%uint63); (11%uint63, 62%uint63); (11%uint63, 62%uint63); (52%uint63, 60%uint63); (54%uint63, 60%uint63); (55%uint63, 60%uint63); (56%uint63, 60%uint63); (57%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (2%uint63, 38%uint63); (20%uint63, 63%uint63); (2%uint63, 40%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (2%uint63, 44%uint63); (2%uint63, 44%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63); (30%uint63, 22%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 12%uint63); (2%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (18%uint63, 21%uint63); (19%uint63, 21%uint63); (2%uint63, 20%uint63); (2%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 59%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 45%uint63); (2%uint63, 47%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (19%uint63, 21%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (52%uint63, 21%uint63); (2%uint63, 42%uint63); (54%uint63, 21%uint63); (2%uint63, 42%uint63); (56%uint63, 21%uint63); (57%uint63, 21%uint63); (57%uint63, 21%uint63); (2%uint63, 53%uint63); (46%uint63, 21%uint63); (2%uint63, 55%uint63); (48%uint63, 21%uint63); (2%uint63, 58%uint63); (2%uint63, 58%uint63); (48%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (41%uint63, 21%uint63); (43%uint63, 21%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_048_00 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RF0LD_0LE0RC_1RD1LB_0RA1RF_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LF0RD_0RE0LC_1LD1RB_0LA1LF_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_01 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RD0LB_1RA0RE_1RD0LD_0LE0LC_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RF_0LD0RB_1LA0LE_1LD0RD_0RE0RC_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0LC_1RE0RC_0LB1RA_0RA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LD0RC_1LE0LC_0RB1LA_0LA0RD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_048_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_1RE1LF_0RB0RD_0LD0LE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_1LE1RF_0LB0LD_0RD0RE_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0LD0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0RD0LD_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0LD0RD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0RD0LD_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0LD0RD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0RD0LD_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0LE0RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0RE0LD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0RB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0LB0LD_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_0RG0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_0LG0LD_0RE---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0LF_1LB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0RF_1RB0LD_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0RF_0LC1LF_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0LF_0RC1RF_0RE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LD0RF_1RC1LG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RD0LF_1LC1RG_0RE---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0LF0LC_1RC1LE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0RF0RC_1LC1RE_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RC1LE_0RF0LC_0LD1LF_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LC1RE_0LF0RC_0RD1RF_0RF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RF1LE_0LD0LC_0RB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LF1RE_0RD0RC_0LB0LD_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0RD_1RF1LE_0LD0LF_0RB0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0LD_1LF1RE_0RD0RF_0LB0LD_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0RD_1RC1LE_0LD0LC_1LC1RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0LD_1LC1RE_0RD0RC_1RC1LA_0RE---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_048_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0RD_1RC1LE_0LD0LC_1RA0LC_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0LD_1LC1RE_0RD0RC_1LA0RC_0RE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0RD_1RC1LE_0LD0LC_1RA1RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0LD_1LC1RE_0RD0RC_1LA1LA_0RE---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1LD_0RE0LF_---0LF_1LA1LC_0RF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF1RD_0LE0RF_---0RF_1RA1RC_0LF0LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LF1RD_1RA0RE_0RB0LC_1LE1LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RF1LD_1LA0LE_0LB0RC_1RE1RD_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE0LD_1LC1LF_1LA0RA_1LD1RE_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE0RD_1RC1RF_1RA0LA_1RD1LE_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_23 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0LD_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0RD_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_24 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0LD_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0RD_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_25 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RC_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LC_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_26 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RC_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LC_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_27 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RD_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LD_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_28 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RD_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LD_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_29 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RE_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LE_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_30 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF0RE_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF0LE_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_31 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1LD_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1RD_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_32 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1LD_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1RD_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_33 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1LF_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1RF_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_34 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1RF_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_35 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RB_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LB_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_36 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RB_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LB_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_37 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RE_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LE_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_38 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RE_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LE_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_39 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RG_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LG_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_40 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1LF1RG_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1RF1LG_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_41 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1RD1LF_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1LD1RF_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_42 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE0LD_1RD1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE0RD_1LD1RF_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_43 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE1RD_1LF0LD_1RA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE1LD_1RF0RD_1LA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_44 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_0LE1RD_1LF0LD_1RB0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA0RD_0RE1LD_1RF0RD_1LB0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_45 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LD0LC_1LE1LF_1RB0LB_0RC1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RD0RC_1RE1RF_1LB0RB_0LC1LA_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_46 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LD0LC_1LE1LF_1RD0LB_0RC1RA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RD0RC_1RE1RF_1LD0RB_0LC1LA_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_048_47 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RF0RD_1RC1LE_0LD0LC_1RA1LA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_0LF0LD_1LC1RE_0RD0RC_1LA1RA_0RE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_048_48 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LE1LD_0LC0LA_1RF1RE_---0RD_1RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_1RE1RD_0RC0RA_1LF1LE_---0LD_1LA1LB") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_49 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_1RA1LF_1RB0LB_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_1LA1RF_1LB0RB_1LG0RC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_50 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_1RA1LF_1RB1RE_1RG0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_1LA1RF_1LB1LE_1LG0RC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_51 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE1LD_0LC0RB_1RF0LE_0RA0LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE1RD_0RC0LB_1LF0RE_0LA0RA_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_52 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE1LD_0LC0RB_1RF0LE_0RA1LA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE1RD_0RC0LB_1LF0RE_0LA1RA_---1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_53 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LC_1RA0RE_1RF1RB_0RB0LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD1RC_1LA0LE_1LF1LB_0LB0RC_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_54 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LC_1RA0RE_1RF1RB_0RB0LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD1RC_1LA0LE_1LF1LB_0LB0RF_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_55 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LD_1LB1LE_1LD0RF_---1RA_1RF0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RD_1RB1RE_1RD0LF_---1LA_1LF0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_56 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LD1LC_1LE0RF_1LF0LD_1RD1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RD1RC_1RE0LF_1RF0RD_1LD1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_57 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LA1LD_0RE0LF_---0RD_1LG1LC_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_0RA1RD_0LE0RF_---0LD_1RG1RC_1LA1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_58 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RB0LD_0LB0LF_1RA1RC_1LE0LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LB0RD_0RB0RF_1LA1LC_1RE0RA_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_59 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB0RD_1LA1RF_1RC---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB0LD_1RA1LF_1LC---_0RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_60 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB0RD_1LA1RF_1RC---_0LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB0LD_1RA1LF_1LC---_0RE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_61 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB1LC_1LA1RF_1RC---_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB1RC_1RA1LF_1LC---_0RC0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_62 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB1LC_1LA1RF_1RC---_0LE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB1RC_1RA1LF_1LC---_0RE0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_048_63 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA1LD_0LC0LB_0LF0RG_---1LB_0RF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA1RD_0RC0RB_0RF0LG_---1RB_0LF1LB") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_64 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0LE0LF_1RA0RF_1LB0RF_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0RE0RF_1LA0LF_1RB0LF_---0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_65 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0LC_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0RC_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_66 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0LC_1RB0LF_0LA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0RC_1LB0RF_0RA0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_67 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0RC_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0LC_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_68 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0RD_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0LD_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_69 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0RF_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0LF_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_70 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1LC_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1RC_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_71 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1LC_1RB0LF_0LA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1RC_1LB0RF_0RA0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_72 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1LE_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1RE_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_73 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1LF_0LF0LE_0RA0LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1RF_0RF0RE_0LA0RB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_74 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1RB_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1LB_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_75 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1RD_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1LD_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_76 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE1RG_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE1LG_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_77 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1RC1LE_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1LC1RE_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_78 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1RE0LB_0RA---_0RG0LF_0RC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1LE0RB_0LA---_0LG0RF_0LC0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_79 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LA0LD_0RD0RE_0LC1RC_1RG---_1RA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RA0RD_0LD0LE_0RC1LC_1LG---_1LA1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_80 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LB_0LE1LF_1LA0LB_0RA0RB_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RB_0RE1RF_1RA0RB_0LA0LB_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_81 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LC0LD_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RC0RD_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_82 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LC0LD_1RB0LF_0LA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RC0RD_1LB0RF_0RA0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_83 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LC1RD_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RC1LD_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_84 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LC1RD_1RB0LF_0LA0LD_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RC1LD_1LB0RF_0RA0RD_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_85 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0RD1LE_1RB0LC_1RG---_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0LD1RE_1LB0RC_1LG---_1LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_86 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_0RD0RE_1RB0LC_1RG---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_0LD0LE_1LB0RC_1LG---_1LA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_87 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_1RE1RF_1RA0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_1LE1LF_1LA0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_88 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_1RE1RF_1RB0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_1LE1LF_1LB0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_89 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_1RE1RF_1RD0LF_0LA0LC_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_1LE1LF_1LD0RF_0RA0RC_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_90 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RF0RD_1LB1LE_0LD1LG_---1RA_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC1LG_1LF0LD_1RB1RE_0RD1RG_---1LA_1RC0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_91 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LD_1LE0RE_1RF0LC_0LG1RA_1RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RD_1RE0LE_1LF0RC_0RG1LA_1LD0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_92 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LD_1LE0RE_1RF0LC_1LA1RA_0LE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RD_1RE0LE_1LF0RC_1RA1LA_0RE1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_93 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LD_1LE0RE_1RF0LC_1LA1RA_1RD1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RD_1RE0LE_1LF0RC_1RA1LA_1LD1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_94 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1LC0LE_0LF1LF_1RA1LG_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1RC0RE_0RF1RF_1LA1RG_0LD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_95 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_1RE1RG_1LF0RD_1RA0LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RE_1LE1LG_1RF0LD_1LA0RG_1RF0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_96 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LF_1RE0RA_0LC0LG_1LE1LF_0RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RF_1LE0LA_0RC0RG_1RE1RF_0LF0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_048_97 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_0LE0LF_1LF1LE_1RC1LG_0LD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_0RE0RF_1RF1RE_1LC1RG_0RD0LG") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_048_98 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD0LD_1LE0RA_0LF0LC_1LB0LC_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RA_0LD0RD_1RE0LA_0RF0RC_1RB0RC_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_048_99 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RD_---0RE_0LA1LF_1LE1LA_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LD_---0LE_0RA1RF_1RE1RA_0LA1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
