(* FAR7_053.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 53/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 7%uint63); (11%uint63, 4%uint63); (15%uint63, 5%uint63); (6%uint63, 10%uint63); (9%uint63, 12%uint63); (26%uint63, 8%uint63); (13%uint63, 40%uint63); (9%uint63, 14%uint63); (47%uint63, 19%uint63); (20%uint63, 42%uint63); (11%uint63, 17%uint63); (23%uint63, 43%uint63); (15%uint63, 25%uint63); (24%uint63, 44%uint63); (11%uint63, 21%uint63); (61%uint63, 30%uint63); (18%uint63, 10%uint63); (60%uint63, 28%uint63); (9%uint63, 35%uint63); (15%uint63, 41%uint63); (22%uint63, 10%uint63); (62%uint63, 32%uint63); (15%uint63, 45%uint63); (15%uint63, 48%uint63); (16%uint63, 12%uint63); (11%uint63, 33%uint63); (63%uint63, 39%uint63); (9%uint63, 36%uint63); (61%uint63, 50%uint63); (9%uint63, 46%uint63); (61%uint63, 57%uint63); (9%uint63, 37%uint63); (27%uint63, 10%uint63); (61%uint63, 57%uint63); (49%uint63, 44%uint63); (51%uint63, 44%uint63); (52%uint63, 44%uint63); (53%uint63, 44%uint63); (9%uint63, 38%uint63); (13%uint63, 40%uint63); (29%uint63, 12%uint63); (13%uint63, 40%uint63); (13%uint63, 40%uint63); (13%uint63, 40%uint63); (31%uint63, 12%uint63); (49%uint63, 44%uint63); (11%uint63, 33%uint63); (34%uint63, 12%uint63); (15%uint63, 48%uint63); (9%uint63, 46%uint63); (15%uint63, 48%uint63); (15%uint63, 48%uint63); (15%uint63, 48%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (63%uint63, 39%uint63); (9%uint63, 46%uint63); (61%uint63, 30%uint63); (63%uint63, 39%uint63); (11%uint63, 33%uint63); (11%uint63, 33%uint63); (11%uint63, 33%uint63); (11%uint63, 33%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (14%uint63, 2%uint63); (15%uint63, 3%uint63); (16%uint63, 4%uint63); (58%uint63, 5%uint63); (59%uint63, 51%uint63); (32%uint63, 25%uint63); (34%uint63, 27%uint63); (35%uint63, 28%uint63); (36%uint63, 31%uint63); (48%uint63, 45%uint63); (49%uint63, 46%uint63); (49%uint63, 46%uint63); (57%uint63, 17%uint63); (57%uint63, 19%uint63); (57%uint63, 20%uint63); (57%uint63, 21%uint63); (14%uint63, 18%uint63); (15%uint63, 6%uint63); (14%uint63, 22%uint63); (14%uint63, 23%uint63); (14%uint63, 24%uint63); (15%uint63, 7%uint63); (15%uint63, 8%uint63); (15%uint63, 9%uint63); (58%uint63, 26%uint63); (59%uint63, 52%uint63); (58%uint63, 29%uint63); (58%uint63, 30%uint63); (59%uint63, 53%uint63); (59%uint63, 54%uint63); (58%uint63, 33%uint63); (57%uint63, 38%uint63); (59%uint63, 55%uint63); (57%uint63, 42%uint63); (57%uint63, 43%uint63); (57%uint63, 44%uint63); (15%uint63, 10%uint63); (14%uint63, 37%uint63); (15%uint63, 11%uint63); (15%uint63, 12%uint63); (15%uint63, 12%uint63); (14%uint63, 39%uint63); (14%uint63, 40%uint63); (14%uint63, 41%uint63); (58%uint63, 47%uint63); (58%uint63, 47%uint63); (59%uint63, 55%uint63); (57%uint63, 50%uint63); (57%uint63, 50%uint63); (14%uint63, 41%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 56%uint63); (59%uint63, 60%uint63); (57%uint63, 17%uint63); (57%uint63, 63%uint63); (57%uint63, 63%uint63); (59%uint63, 60%uint63); (36%uint63, 31%uint63); (36%uint63, 31%uint63); (14%uint63, 24%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (21%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (31%uint63, 30%uint63); (32%uint63, 30%uint63); (33%uint63, 30%uint63); (34%uint63, 30%uint63); (39%uint63, 30%uint63); (40%uint63, 30%uint63); (40%uint63, 30%uint63); (51%uint63, 48%uint63); (13%uint63, 37%uint63); (17%uint63, 41%uint63); (19%uint63, 44%uint63); (15%uint63, 38%uint63); (13%uint63, 53%uint63); (60%uint63, 48%uint63); (61%uint63, 48%uint63); (19%uint63, 44%uint63); (12%uint63, 22%uint63); (61%uint63, 48%uint63); (61%uint63, 48%uint63); (61%uint63, 48%uint63); (61%uint63, 48%uint63); (17%uint63, 52%uint63); (15%uint63, 45%uint63); (14%uint63, 25%uint63); (16%uint63, 23%uint63); (61%uint63, 48%uint63); (61%uint63, 48%uint63); (18%uint63, 24%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (20%uint63, 10%uint63); (16%uint63, 35%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (12%uint63, 26%uint63); (13%uint63, 53%uint63); (13%uint63, 53%uint63); (51%uint63, 48%uint63); (18%uint63, 29%uint63); (14%uint63, 36%uint63); (17%uint63, 52%uint63); (17%uint63, 52%uint63); (15%uint63, 62%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (15%uint63, 63%uint63); (51%uint63, 48%uint63); (51%uint63, 48%uint63); (16%uint63, 54%uint63); (16%uint63, 55%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (35%uint63, 21%uint63); (38%uint63, 22%uint63); (39%uint63, 23%uint63); (52%uint63, 24%uint63); (54%uint63, 25%uint63); (62%uint63, 26%uint63); (62%uint63, 27%uint63); (62%uint63, 28%uint63); (62%uint63, 29%uint63); (62%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 56%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (12%uint63, 57%uint63); (37%uint63, 34%uint63); (49%uint63, 40%uint63); (41%uint63, 33%uint63); (16%uint63, 31%uint63); (14%uint63, 32%uint63); (35%uint63, 46%uint63); (61%uint63, 59%uint63); (39%uint63, 23%uint63); (35%uint63, 47%uint63); (35%uint63, 48%uint63); (18%uint63, 36%uint63); (54%uint63, 25%uint63); (49%uint63, 40%uint63); (49%uint63, 40%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (62%uint63, 27%uint63); (16%uint63, 42%uint63); (16%uint63, 43%uint63); (35%uint63, 58%uint63); (41%uint63, 50%uint63); (35%uint63, 60%uint63); (41%uint63, 51%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (12%uint63, 30%uint63); (20%uint63, 10%uint63); (12%uint63, 30%uint63); (62%uint63, 29%uint63); (35%uint63, 60%uint63); (14%uint63, 53%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (34%uint63, 21%uint63); (38%uint63, 22%uint63); (39%uint63, 23%uint63); (48%uint63, 24%uint63); (49%uint63, 25%uint63); (61%uint63, 26%uint63); (61%uint63, 27%uint63); (61%uint63, 28%uint63); (61%uint63, 29%uint63); (61%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 58%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (12%uint63, 59%uint63); (36%uint63, 33%uint63); (44%uint63, 37%uint63); (47%uint63, 46%uint63); (14%uint63, 31%uint63); (34%uint63, 40%uint63); (57%uint63, 51%uint63); (39%uint63, 23%uint63); (16%uint63, 32%uint63); (34%uint63, 43%uint63); (34%uint63, 45%uint63); (12%uint63, 30%uint63); (36%uint63, 62%uint63); (36%uint63, 63%uint63); (12%uint63, 30%uint63); (49%uint63, 25%uint63); (12%uint63, 30%uint63); (18%uint63, 35%uint63); (61%uint63, 27%uint63); (34%uint63, 50%uint63); (34%uint63, 56%uint63); (12%uint63, 30%uint63); (20%uint63, 10%uint63); (47%uint63, 46%uint63); (44%uint63, 37%uint63); (47%uint63, 46%uint63); (44%uint63, 37%uint63); (12%uint63, 30%uint63); (61%uint63, 29%uint63); (36%uint63, 63%uint63); (36%uint63, 63%uint63); (12%uint63, 30%uint63); (34%uint63, 60%uint63); (14%uint63, 53%uint63); (14%uint63, 55%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (33%uint63, 2%uint63); (34%uint63, 3%uint63); (35%uint63, 4%uint63); (42%uint63, 5%uint63); (42%uint63, 6%uint63); (42%uint63, 7%uint63); (42%uint63, 8%uint63); (42%uint63, 9%uint63); (42%uint63, 10%uint63); (42%uint63, 10%uint63); (33%uint63, 15%uint63); (33%uint63, 16%uint63); (33%uint63, 17%uint63); (33%uint63, 18%uint63); (34%uint63, 37%uint63); (34%uint63, 38%uint63); (34%uint63, 39%uint63); (34%uint63, 40%uint63); (33%uint63, 24%uint63); (33%uint63, 25%uint63); (33%uint63, 26%uint63); (33%uint63, 27%uint63); (33%uint63, 27%uint63); (34%uint63, 41%uint63); (34%uint63, 48%uint63); (34%uint63, 49%uint63); (34%uint63, 49%uint63); (43%uint63, 56%uint63); (44%uint63, 57%uint63); (45%uint63, 58%uint63); (46%uint63, 59%uint63); (32%uint63, 11%uint63); (32%uint63, 12%uint63); (32%uint63, 13%uint63); (32%uint63, 14%uint63); (47%uint63, 61%uint63); (35%uint63, 28%uint63); (35%uint63, 29%uint63); (35%uint63, 30%uint63); (35%uint63, 31%uint63); (35%uint63, 36%uint63); (32%uint63, 19%uint63); (32%uint63, 20%uint63); (32%uint63, 21%uint63); (32%uint63, 22%uint63); (32%uint63, 23%uint63); (32%uint63, 23%uint63); (35%uint63, 55%uint63); (35%uint63, 55%uint63); (42%uint63, 60%uint63); (42%uint63, 60%uint63); (42%uint63, 50%uint63); (42%uint63, 51%uint63); (42%uint63, 51%uint63); (47%uint63, 61%uint63); (42%uint63, 62%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (42%uint63, 63%uint63); (42%uint63, 10%uint63); (42%uint63, 63%uint63); (42%uint63, 52%uint63); (42%uint63, 53%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (20%uint63, 2%uint63); (21%uint63, 3%uint63); (22%uint63, 4%uint63); (36%uint63, 5%uint63); (36%uint63, 6%uint63); (36%uint63, 7%uint63); (36%uint63, 8%uint63); (36%uint63, 9%uint63); (36%uint63, 10%uint63); (36%uint63, 10%uint63); (21%uint63, 37%uint63); (21%uint63, 38%uint63); (21%uint63, 39%uint63); (21%uint63, 40%uint63); (20%uint63, 11%uint63); (20%uint63, 12%uint63); (20%uint63, 13%uint63); (20%uint63, 14%uint63); (19%uint63, 15%uint63); (19%uint63, 16%uint63); (19%uint63, 17%uint63); (19%uint63, 18%uint63); (21%uint63, 47%uint63); (21%uint63, 48%uint63); (21%uint63, 49%uint63); (21%uint63, 49%uint63); (20%uint63, 23%uint63); (42%uint63, 55%uint63); (43%uint63, 56%uint63); (44%uint63, 57%uint63); (45%uint63, 58%uint63); (20%uint63, 24%uint63); (20%uint63, 25%uint63); (20%uint63, 26%uint63); (20%uint63, 26%uint63); (19%uint63, 27%uint63); (22%uint63, 28%uint63); (22%uint63, 29%uint63); (22%uint63, 30%uint63); (22%uint63, 31%uint63); (46%uint63, 58%uint63); (19%uint63, 32%uint63); (19%uint63, 33%uint63); (19%uint63, 34%uint63); (19%uint63, 35%uint63); (19%uint63, 35%uint63); (22%uint63, 41%uint63); (22%uint63, 63%uint63); (22%uint63, 63%uint63); (36%uint63, 9%uint63); (36%uint63, 9%uint63); (36%uint63, 50%uint63); (36%uint63, 51%uint63); (36%uint63, 51%uint63); (36%uint63, 59%uint63); (36%uint63, 60%uint63); (36%uint63, 61%uint63); (36%uint63, 62%uint63); (36%uint63, 52%uint63); (36%uint63, 53%uint63); (36%uint63, 54%uint63); (36%uint63, 54%uint63); (46%uint63, 58%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (43%uint63, 21%uint63); (44%uint63, 22%uint63); (45%uint63, 23%uint63); (49%uint63, 24%uint63); (50%uint63, 25%uint63); (60%uint63, 26%uint63); (60%uint63, 27%uint63); (60%uint63, 28%uint63); (60%uint63, 29%uint63); (60%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (52%uint63, 32%uint63); (15%uint63, 37%uint63); (14%uint63, 31%uint63); (19%uint63, 48%uint63); (53%uint63, 38%uint63); (52%uint63, 46%uint63); (52%uint63, 47%uint63); (16%uint63, 34%uint63); (18%uint63, 33%uint63); (52%uint63, 56%uint63); (52%uint63, 57%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (43%uint63, 51%uint63); (43%uint63, 54%uint63); (43%uint63, 55%uint63); (14%uint63, 41%uint63); (14%uint63, 42%uint63); (20%uint63, 10%uint63); (43%uint63, 55%uint63); (43%uint63, 55%uint63); (12%uint63, 30%uint63); (45%uint63, 23%uint63); (60%uint63, 27%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (14%uint63, 58%uint63); (14%uint63, 59%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (43%uint63, 55%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63); (15%uint63, 37%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (39%uint63, 21%uint63); (40%uint63, 22%uint63); (41%uint63, 23%uint63); (55%uint63, 24%uint63); (57%uint63, 25%uint63); (57%uint63, 26%uint63); (57%uint63, 27%uint63); (57%uint63, 28%uint63); (57%uint63, 29%uint63); (57%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 36%uint63); (12%uint63, 37%uint63); (12%uint63, 43%uint63); (12%uint63, 45%uint63); (12%uint63, 45%uint63); (12%uint63, 45%uint63); (12%uint63, 45%uint63); (12%uint63, 45%uint63); (50%uint63, 33%uint63); (15%uint63, 35%uint63); (17%uint63, 38%uint63); (14%uint63, 31%uint63); (19%uint63, 46%uint63); (16%uint63, 32%uint63); (50%uint63, 58%uint63); (50%uint63, 59%uint63); (18%uint63, 34%uint63); (39%uint63, 49%uint63); (39%uint63, 51%uint63); (39%uint63, 52%uint63); (15%uint63, 60%uint63); (50%uint63, 59%uint63); (15%uint63, 61%uint63); (50%uint63, 59%uint63); (20%uint63, 10%uint63); (17%uint63, 38%uint63); (17%uint63, 38%uint63); (12%uint63, 30%uint63); (41%uint63, 23%uint63); (12%uint63, 30%uint63); (12%uint63, 30%uint63); (15%uint63, 61%uint63); (15%uint63, 61%uint63); (39%uint63, 52%uint63); (19%uint63, 46%uint63); (39%uint63, 52%uint63); (14%uint63, 42%uint63); (14%uint63, 44%uint63); (16%uint63, 47%uint63); (16%uint63, 48%uint63); (15%uint63, 35%uint63); (15%uint63, 35%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 6%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (9%uint63, 15%uint63); (4%uint63, 18%uint63); (4%uint63, 19%uint63); (4%uint63, 39%uint63); (44%uint63, 20%uint63); (45%uint63, 21%uint63); (46%uint63, 22%uint63); (47%uint63, 23%uint63); (48%uint63, 33%uint63); (24%uint63, 15%uint63); (5%uint63, 29%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (5%uint63, 32%uint63); (51%uint63, 25%uint63); (52%uint63, 26%uint63); (53%uint63, 27%uint63); (54%uint63, 28%uint63); (4%uint63, 49%uint63); (34%uint63, 15%uint63); (35%uint63, 15%uint63); (36%uint63, 15%uint63); (37%uint63, 15%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (60%uint63, 40%uint63); (4%uint63, 55%uint63); (4%uint63, 56%uint63); (4%uint63, 57%uint63); (4%uint63, 57%uint63); (61%uint63, 41%uint63); (5%uint63, 42%uint63); (37%uint63, 15%uint63); (60%uint63, 40%uint63); (7%uint63, 14%uint63); (61%uint63, 41%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (4%uint63, 19%uint63); (5%uint63, 50%uint63); (7%uint63, 38%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (4%uint63, 39%uint63); (5%uint63, 58%uint63); (5%uint63, 59%uint63); (5%uint63, 59%uint63); (7%uint63, 43%uint63); (7%uint63, 43%uint63); (4%uint63, 39%uint63); (4%uint63, 19%uint63); (48%uint63, 33%uint63); (48%uint63, 33%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (14%uint63, 9%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 19%uint63); (37%uint63, 61%uint63); (44%uint63, 20%uint63); (45%uint63, 21%uint63); (46%uint63, 22%uint63); (47%uint63, 23%uint63); (5%uint63, 35%uint63); (49%uint63, 32%uint63); (6%uint63, 28%uint63); (6%uint63, 29%uint63); (6%uint63, 30%uint63); (6%uint63, 31%uint63); (51%uint63, 24%uint63); (52%uint63, 25%uint63); (53%uint63, 26%uint63); (54%uint63, 27%uint63); (40%uint63, 62%uint63); (41%uint63, 63%uint63); (42%uint63, 63%uint63); (43%uint63, 63%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (60%uint63, 33%uint63); (43%uint63, 63%uint63); (49%uint63, 36%uint63); (6%uint63, 38%uint63); (60%uint63, 33%uint63); (5%uint63, 48%uint63); (7%uint63, 15%uint63); (49%uint63, 36%uint63); (5%uint63, 55%uint63); (5%uint63, 56%uint63); (5%uint63, 57%uint63); (5%uint63, 57%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (5%uint63, 19%uint63); (6%uint63, 50%uint63); (5%uint63, 19%uint63); (7%uint63, 34%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (5%uint63, 35%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 39%uint63); (7%uint63, 39%uint63); (5%uint63, 35%uint63); (37%uint63, 61%uint63); (37%uint63, 61%uint63); (37%uint63, 61%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (8%uint63, 4%uint63); (9%uint63, 27%uint63); (5%uint63, 15%uint63); (5%uint63, 16%uint63); (5%uint63, 17%uint63); (5%uint63, 18%uint63); (5%uint63, 28%uint63); (44%uint63, 19%uint63); (45%uint63, 20%uint63); (46%uint63, 21%uint63); (47%uint63, 22%uint63); (50%uint63, 29%uint63); (6%uint63, 23%uint63); (6%uint63, 24%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (51%uint63, 32%uint63); (52%uint63, 33%uint63); (53%uint63, 34%uint63); (54%uint63, 35%uint63); (7%uint63, 10%uint63); (7%uint63, 11%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (36%uint63, 27%uint63); (6%uint63, 31%uint63); (60%uint63, 38%uint63); (61%uint63, 37%uint63); (7%uint63, 14%uint63); (39%uint63, 27%uint63); (40%uint63, 27%uint63); (41%uint63, 27%uint63); (42%uint63, 27%uint63); (5%uint63, 48%uint63); (60%uint63, 38%uint63); (42%uint63, 27%uint63); (5%uint63, 55%uint63); (5%uint63, 56%uint63); (5%uint63, 57%uint63); (5%uint63, 57%uint63); (61%uint63, 37%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (5%uint63, 18%uint63); (6%uint63, 49%uint63); (7%uint63, 30%uint63); (5%uint63, 18%uint63); (5%uint63, 28%uint63); (5%uint63, 28%uint63); (5%uint63, 28%uint63); (5%uint63, 28%uint63); (6%uint63, 58%uint63); (6%uint63, 59%uint63); (6%uint63, 59%uint63); (7%uint63, 43%uint63); (7%uint63, 43%uint63); (5%uint63, 28%uint63); (5%uint63, 18%uint63); (50%uint63, 29%uint63); (50%uint63, 29%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 5%uint63); (21%uint63, 30%uint63); (3%uint63, 6%uint63); (3%uint63, 7%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (3%uint63, 8%uint63); (27%uint63, 30%uint63); (3%uint63, 9%uint63); (3%uint63, 11%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (3%uint63, 19%uint63); (4%uint63, 5%uint63); (10%uint63, 5%uint63); (12%uint63, 5%uint63); (13%uint63, 5%uint63); (14%uint63, 5%uint63); (15%uint63, 5%uint63); (16%uint63, 5%uint63); (20%uint63, 5%uint63); (20%uint63, 5%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (3%uint63, 54%uint63); (3%uint63, 55%uint63); (3%uint63, 56%uint63); (3%uint63, 57%uint63); (3%uint63, 58%uint63); (3%uint63, 59%uint63); (3%uint63, 59%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (3%uint63, 46%uint63); (3%uint63, 47%uint63); (3%uint63, 48%uint63); (3%uint63, 19%uint63); (3%uint63, 48%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (39%uint63, 5%uint63); (40%uint63, 5%uint63); (41%uint63, 5%uint63); (42%uint63, 5%uint63)].
Local Definition dfa_16 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 30%uint63); (12%uint63, 31%uint63); (12%uint63, 33%uint63); (12%uint63, 34%uint63); (12%uint63, 36%uint63); (12%uint63, 38%uint63); (12%uint63, 40%uint63); (12%uint63, 46%uint63); (12%uint63, 46%uint63); (13%uint63, 32%uint63); (13%uint63, 37%uint63); (14%uint63, 35%uint63); (13%uint63, 43%uint63); (13%uint63, 45%uint63); (15%uint63, 59%uint63); (13%uint63, 48%uint63); (14%uint63, 39%uint63); (13%uint63, 50%uint63); (15%uint63, 60%uint63); (13%uint63, 51%uint63); (15%uint63, 61%uint63); (15%uint63, 62%uint63); (14%uint63, 41%uint63); (15%uint63, 62%uint63); (14%uint63, 42%uint63); (13%uint63, 51%uint63); (15%uint63, 62%uint63); (14%uint63, 44%uint63); (20%uint63, 10%uint63); (14%uint63, 47%uint63); (14%uint63, 47%uint63); (17%uint63, 53%uint63); (18%uint63, 63%uint63); (17%uint63, 55%uint63); (18%uint63, 63%uint63); (17%uint63, 58%uint63); (17%uint63, 58%uint63); (18%uint63, 63%uint63); (16%uint63, 52%uint63); (16%uint63, 54%uint63); (16%uint63, 56%uint63); (16%uint63, 57%uint63); (19%uint63, 49%uint63)].
Local Definition dfa_17 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (21%uint63, 5%uint63); (22%uint63, 38%uint63); (23%uint63, 39%uint63); (24%uint63, 40%uint63); (25%uint63, 41%uint63); (30%uint63, 42%uint63); (31%uint63, 43%uint63); (32%uint63, 44%uint63); (33%uint63, 45%uint63); (26%uint63, 46%uint63); (27%uint63, 47%uint63); (28%uint63, 48%uint63); (29%uint63, 49%uint63); (35%uint63, 50%uint63); (36%uint63, 51%uint63); (37%uint63, 52%uint63); (37%uint63, 52%uint63); (34%uint63, 53%uint63); (34%uint63, 53%uint63); (54%uint63, 6%uint63); (7%uint63, 4%uint63); (8%uint63, 4%uint63); (9%uint63, 4%uint63); (10%uint63, 4%uint63); (15%uint63, 4%uint63); (16%uint63, 4%uint63); (17%uint63, 4%uint63); (18%uint63, 4%uint63); (54%uint63, 11%uint63); (54%uint63, 12%uint63); (54%uint63, 13%uint63); (54%uint63, 14%uint63); (18%uint63, 4%uint63); (54%uint63, 19%uint63); (54%uint63, 20%uint63); (54%uint63, 20%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (24%uint63, 40%uint63); (24%uint63, 40%uint63); (24%uint63, 40%uint63); (24%uint63, 40%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (22%uint63, 38%uint63); (24%uint63, 40%uint63); (24%uint63, 40%uint63); (24%uint63, 40%uint63); (22%uint63, 38%uint63); (55%uint63, 61%uint63); (56%uint63, 62%uint63); (57%uint63, 63%uint63); (58%uint63, 63%uint63); (59%uint63, 63%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (25%uint63, 41%uint63); (25%uint63, 41%uint63); (25%uint63, 41%uint63)].
Local Definition dfa_18 : ExplicitDFA.config_t := [(0%uint63, 3%uint63); (2%uint63, 4%uint63); (21%uint63, 5%uint63); (26%uint63, 38%uint63); (27%uint63, 39%uint63); (28%uint63, 40%uint63); (29%uint63, 41%uint63); (22%uint63, 42%uint63); (23%uint63, 43%uint63); (24%uint63, 44%uint63); (25%uint63, 45%uint63); (33%uint63, 46%uint63); (34%uint63, 47%uint63); (35%uint63, 48%uint63); (36%uint63, 49%uint63); (30%uint63, 51%uint63); (31%uint63, 52%uint63); (32%uint63, 53%uint63); (32%uint63, 53%uint63); (37%uint63, 50%uint63); (37%uint63, 50%uint63); (54%uint63, 6%uint63); (54%uint63, 11%uint63); (54%uint63, 12%uint63); (54%uint63, 13%uint63); (54%uint63, 14%uint63); (7%uint63, 4%uint63); (8%uint63, 4%uint63); (9%uint63, 4%uint63); (10%uint63, 4%uint63); (54%uint63, 19%uint63); (54%uint63, 20%uint63); (54%uint63, 20%uint63); (15%uint63, 4%uint63); (16%uint63, 4%uint63); (17%uint63, 4%uint63); (18%uint63, 4%uint63); (18%uint63, 4%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (26%uint63, 38%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (28%uint63, 40%uint63); (55%uint63, 61%uint63); (56%uint63, 62%uint63); (57%uint63, 63%uint63); (58%uint63, 63%uint63); (59%uint63, 63%uint63); (60%uint63, 63%uint63); (60%uint63, 63%uint63); (29%uint63, 41%uint63); (29%uint63, 41%uint63); (29%uint63, 41%uint63)].
Local Definition dfa_19 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (17%uint63, 3%uint63); (34%uint63, 4%uint63); (34%uint63, 5%uint63); (34%uint63, 10%uint63); (38%uint63, 11%uint63); (39%uint63, 12%uint63); (8%uint63, 6%uint63); (8%uint63, 7%uint63); (34%uint63, 29%uint63); (57%uint63, 13%uint63); (58%uint63, 14%uint63); (34%uint63, 15%uint63); (34%uint63, 16%uint63); (34%uint63, 22%uint63); (34%uint63, 23%uint63); (8%uint63, 26%uint63); (39%uint63, 20%uint63); (39%uint63, 21%uint63); (58%uint63, 24%uint63); (58%uint63, 25%uint63); (34%uint63, 30%uint63); (34%uint63, 31%uint63); (34%uint63, 27%uint63); (34%uint63, 28%uint63); (39%uint63, 48%uint63); (34%uint63, 32%uint63); (34%uint63, 33%uint63); (34%uint63, 62%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 42%uint63); (34%uint63, 43%uint63); (8%uint63, 35%uint63); (39%uint63, 51%uint63); (39%uint63, 40%uint63); (39%uint63, 41%uint63); (8%uint63, 18%uint63); (8%uint63, 19%uint63); (58%uint63, 44%uint63); (58%uint63, 45%uint63); (34%uint63, 29%uint63); (34%uint63, 29%uint63); (34%uint63, 46%uint63); (34%uint63, 47%uint63); (34%uint63, 33%uint63); (34%uint63, 33%uint63); (58%uint63, 61%uint63); (39%uint63, 56%uint63); (39%uint63, 59%uint63); (58%uint63, 61%uint63); (39%uint63, 54%uint63); (39%uint63, 55%uint63); (58%uint63, 60%uint63); (58%uint63, 63%uint63); (58%uint63, 45%uint63); (8%uint63, 26%uint63); (8%uint63, 26%uint63); (58%uint63, 45%uint63); (34%uint63, 28%uint63); (34%uint63, 16%uint63); (34%uint63, 62%uint63); (34%uint63, 28%uint63)].
Local Definition dfa_20 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 4%uint63); (3%uint63, 30%uint63); (7%uint63, 39%uint63); (5%uint63, 30%uint63); (8%uint63, 39%uint63); (6%uint63, 9%uint63); (6%uint63, 10%uint63); (6%uint63, 11%uint63); (12%uint63, 30%uint63); (13%uint63, 30%uint63); (14%uint63, 30%uint63); (15%uint63, 39%uint63); (16%uint63, 39%uint63); (17%uint63, 39%uint63); (6%uint63, 18%uint63); (6%uint63, 19%uint63); (6%uint63, 20%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 39%uint63); (25%uint63, 39%uint63); (26%uint63, 39%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 28%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (26%uint63, 39%uint63); (59%uint63, 31%uint63); (60%uint63, 32%uint63); (63%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (40%uint63, 30%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (62%uint63, 39%uint63); (41%uint63, 30%uint63); (62%uint63, 39%uint63); (42%uint63, 30%uint63); (62%uint63, 39%uint63); (44%uint63, 30%uint63); (62%uint63, 39%uint63); (46%uint63, 30%uint63); (62%uint63, 39%uint63); (48%uint63, 30%uint63); (50%uint63, 30%uint63); (50%uint63, 30%uint63); (26%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (7%uint63, 43%uint63); (7%uint63, 45%uint63); (54%uint63, 30%uint63); (6%uint63, 11%uint63); (7%uint63, 47%uint63)].

(* ngram_4 mir=True *)
Lemma nonhalt_053_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LA_1RE1RF_---1RD_0LF0LG_1RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RA_1LE1LF_---1LD_0RF0RG_1LA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LF_---1RE_1RD0RF_1LC0RG_1RC1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RF_---1LE_1LD0LF_1RC0LG_1LC1RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_---1RE_1LG1RF_1RG0LG_1RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_---1LE_1RG1LF_1LG0RG_1LB1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_---1RE_1LG1RF_1RG1LB_1RB1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_---1LE_1RG1LF_1LG1RB_1LB1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_0LF0RE_0RF1RD_1LG0LG_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_0RF0LE_0LF1LD_1RG0RG_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_0RF1RD_1RG0LG_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_0LF1LD_1LG0RG_1RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_0RG0LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_0LG0RA_0LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_0RG0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_0LG0RA_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_0RG0LA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_0LG0RA_1RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_0RG0LA_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_0LG0RA_1RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_0RG0LF_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_0LG0RF_1RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_1RB0RE_1RF1RD_1RG0LA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RD_1LB0LE_1LF1LD_1LG0RA_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1RG_0LD1RE_0RC0RF_1RB1RF_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1LG_0RD1LE_0LC0LF_1LB1LF_---0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RA_1LB1LD_0RF1RC_---0RG_1RF1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0LA_1RB1RD_0LF1LC_---0LG_1LF1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1LB0LB_0LD1RF_1RA0RC_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LG_1RB0RB_0RD1LF_1LA0LC_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_---1LB_1RF0RC_0RG1RE_1LB0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_---1RB_1LF0LC_0LG1LE_1RB0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_---1LB_1RF0RC_0RG1RE_1LC0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_---1RB_1LF0LC_0LG1LE_1RC0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_17 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_1LG1LB_1RF0RC_1RD1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_1RG1RB_1LF0LC_1LD1LE_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_1LG1LB_1RF0RC_1RD1RE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_1RG1RB_1LF0LC_1LD1LE_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_1LG1LB_1RF0RC_1RD1RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_1RG1RB_1LF0LC_1LD1LE_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_1LG1LB_1RF0RC_1RD1RE_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_1RG1RB_1LF0LC_1LD1LE_---1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_21 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_1LB1RG_1RF0RC_1RD1RE_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_1RB1LG_1LF0LC_1LD1LE_---0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_1RA0RF_1RD0LA_1RG1RA_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_1LA0LF_1LD0RA_1LG1LA_---1RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_23 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1LE1RE_1LB1RA_---1RG_1RD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1RE1LE_1RB1LA_---1LG_1LD0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_24 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1LE1RE_1LB1RA_---1RG_1RD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1RE1LE_1RB1LA_---1LG_1LD1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_25 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1LE1RG_1RB1RC_---1RD_1RE1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1RE1LG_1LB1LC_---1LD_1LE1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_26 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD0LB_---0LE_0RF1RG_1LB0RC_1RE0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD0RB_---0RE_0LF1LG_1RB0LC_1LE0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_27 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD0LA_0RE0RF_0LB---_1RB1RG_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD0RA_0LE0LF_0RB---_1LB1LG_1LD1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_28 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_1LE0RG_1LB0RF_1RD0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RE_1RE0LG_1RB0LF_1LD0RB_---1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_29 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LC_1RE0LD_1RF0RG_1LA0RF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RC_1LE0RD_1LF0LG_1RA0LF_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_30 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_0LG0RE_0LE1RF_1RB---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_0RG0LE_0RE1LF_1LB---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_31 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1RA0RE_0LA0RF_0LD---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1LA0LE_0RA0LF_0RD---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_32 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1RA0RE_0LA1RF_1RB---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1LA0LE_0RA1LF_1LB---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_33 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1RA0RE_0LE0RF_0LD---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1LA0LE_0RE0LF_0RD---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_34 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1RA0RE_0LE1RF_1RB---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1LA0LE_0RE1LF_1LB---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_35 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1RA0RE_0LF1RF_1RB---_0LA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1LA0LE_0RF1LF_1LB---_0RA1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_36 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD0RC_1RE1RF_---1RC_1RB1LG_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD0LC_1LE1LF_---1LC_1LB1RG_1RF0RF") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_37 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LF_1LA0RD_1RF---_1RD0LG_0LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RF_1RA0LD_1LF---_1LD0RG_0RB0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_38 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LE_1LB0RC_1LC1LA_1RG0RD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RE_1RB0LC_1RC1RA_1LG0LD_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_39 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LB_1RE0LF_1RA0RD_1LE1LC_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RB_1LE0RF_1LA0LD_1RE1RC_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_40 : ~halts (TM_from_str "1RB1LC_1LB1RA_0RF0LD_0LE1RF_1RE0LC_0RG---_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RB1LA_0LF0RD_0RE1LF_1LE0RC_0LG---_1LB1LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_41 : ~halts (TM_from_str "1RB1LC_1LB1RA_0RG0LD_0LE1RF_1RE0LC_0RA---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RB1LA_0LG0RD_0RE1LF_1LE0RC_0LA---_0LA1LD") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_42 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0RD_1RC1LE_0LD0LC_1RB0RG_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RA_1LF0LD_1LC1RE_0RD0RC_1LB0LG_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_43 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0RD_1RC1LE_0LD0LC_1RB1RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RA_1LF0LD_1LC1RE_0RD0RC_1LB1LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_44 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RD0RE_0RG1RF_1LC1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LD0LE_0LG1LF_1RC1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_45 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RD0RE_0RG1RF_1LF1RA_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LD0LE_0LG1LF_1RF1LA_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_46 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RD0RE_1RG1RF_1LC1RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LD0LE_1LG1LF_1RC1LA_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_47 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RD0RE_1RG1RF_1LF1RA_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LD0LE_1LG1LF_1RF1LA_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_48 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE0LE_---0RF_1LG1RE_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LE0RE_---0LF_1RG1LE_1LG0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_49 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE0LE_1RG0RF_0LE1RE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LE0RE_1LG0LF_0RE1LE_0LA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_50 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE0LE_1RG0RF_1LE1RE_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LE0RE_1LG0LF_1RE1LE_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_51 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE0RA_---1RF_0RA0LG_1RE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LE0LA_---1LF_0LA0RG_1LE0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_52 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE1RA_---0RF_1RG0RA_1RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LE1LA_---0LF_1LG0LA_1LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_53 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RF1RE_0LE0RA_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0LF1LE_0RE0LA_---0LG_1RC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_54 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RE1LD_1LC0LC_0RF0RA_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RC_1LE1RD_1RC0RC_0LF0LA_---0LG_1RC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_55 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD1LB_0RF0RA_1RD1LB_---0RG_1LC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD1RB_0LF0LA_1LD1RB_---0LG_1RC1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_56 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD1LB_0RF0RA_1RD1LB_---0RG_1LE1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD1RB_0LF0LA_1LD1RB_---0LG_1RE1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_57 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD0LB_0RE1RC_1RF1RA_0RG0RC_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD0RB_0LE1LC_1LF1LA_0LG0LC_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_58 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1RE0RF_1LF1RB_1RG0LE_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1LE0LF_1RF1LB_1LG0RE_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_59 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG0LD_0RE1LA_1RF0LF_1LD1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG0RD_0LE1RA_1LF0RF_1RD1LE_---1LA") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_60 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG0LD_0RE1LA_1RF1RF_1LD1RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG0RD_0LE1RA_1LF1LF_1RD1LE_---1LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_61 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RE0RA_1RC0RF_1RG1LE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RB_1LE0LA_1LC0LF_1LG1RE_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_62 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RE0RA_1RC0RF_1RG1RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RB_1LE0LA_1LC0LF_1LG1LE_---0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_63 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RE1RC_---0RF_1LA1RG_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RB_1LE1LC_---0LF_1RA1LG_0LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_64 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE1LA_0RG1RA_0LF0LB_1RB1LE_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE1RA_0LG1LA_0RF0RB_1LB1RE_---1LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_65 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LC1LE_1LD0RF_1RG0RF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0RD_1RC1RE_1RD0LF_1LG0LF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_66 : ~halts (TM_from_str "1RB1LC_1LC1RA_0RF0LD_0LE1RF_1RE0LC_0RG---_1RB1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LA_0LF0RD_0RE1LF_1LE0RC_0LG---_1LB1LD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_67 : ~halts (TM_from_str "1RB1LC_1LC1RA_0RG0LD_0LE1RF_1RE0LC_0RA---_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LA_0LG0RD_0RE1LF_1LE0RC_0LA---_0LA1LD") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_68 : ~halts (TM_from_str "1RB1LC_1LC1RC_1RF0LD_0RE1LE_0LF0LA_0RG0RA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LC_1LF0RD_0LE1RE_0RF0RA_0LG0LA_1RB---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_69 : ~halts (TM_from_str "1RB1LC_1LC1RC_1RF0LD_0RE1LE_0LF0LA_1RG0RA_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LC_1LF0RD_0LE1RE_0RF0RA_1LG0LA_1RA---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_70 : ~halts (TM_from_str "1RB1LC_1LC1RC_1RF0LD_0RE1LG_1LB---_0RE0RA_0LF0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LC_1LF0RD_0LE1RG_1RB---_0LE0LA_0RF0RA") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_71 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA0LD_1LE0RG_1RF0LB_---1RG_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LD_0RA0RD_1RE0LG_1LF0RB_---1LG_1LD0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_72 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LE0LD_1LC0RF_1RD1RA_0RG1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LE_1RE0RD_1RC0LF_1LD1LA_0LG1LA_---1LD") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_73 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LG0LD_1RE1LA_0RF0RE_---1RA_1LD1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LG_1RG0RD_1LE1RA_0LF0LE_---1LA_1RD1LA") dfa_16 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_74 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD1LB_1LA0RE_---1RF_0RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LD1RB_1RA0LE_---1LF_0LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_75 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD1LB_1RG0RE_---1RF_1RD0RF_1RA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LD1RB_1LG0LE_---1LF_1LD0LF_1LA0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_76 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RF0LD_1LE0RF_0LF0LC_1RA0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LF0RD_1RE0LF_0RF0RC_1LA0RC_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_77 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_1RF0LC_0LA0RE_1RG0RD_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC---_1RD1RE_1LF0RC_0RA0LE_1LG0LD_1LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_78 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0RG_0LE0RA_1RF1LA_1RA0RE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0LG_0RE0LA_1LF1RA_1LA0LE_---0LF") dfa_17 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_79 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0RG_0LE1LD_1RF1LA_1RA0RE_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0LG_0RE1RD_1LF1RA_1LA0LE_---0LF") dfa_18 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_80 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD0LF_1LE0RG_0LB0LA_0LE1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0RD_1LD0RF_1RE0LG_0RB0RA_0RE1LE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_81 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD1RF_1LE0RC_1LB0LE_0RA1RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0RD_1LD1LF_1RE0LC_1RB0RE_0LA1LG_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_82 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RA_1LB0RE_1RD1RG_1LA0LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0RF_0RD0LA_1RB0LE_1LD1LG_1RA0RD_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_83 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD0RG_0LB1RE_1LF---_1LB0LF_0RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LA_0RD0LG_0RB1LE_1RF---_1RB0RF_0LA1LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_84 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0LD_1LB0RE_0LG1RF_1RG1RB_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0RD_1RB0LE_0RG1LF_1LG1LB_1RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_85 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RG_0LB1LE_0RG0LF_1LA1LD_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LG_0RB1RE_0LG0RF_1RA1RD_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_86 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD1LG_1RE1RD_0LF1RG_---0LA_1LB1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD1RG_1LE1LD_0RF1LG_---0RA_1RB1LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_87 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD0RE_1LE1RF_1LA1LF_0RG0LC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LB_1LD0LE_1RE1LF_1RA1RF_0LG0RC_---0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_88 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD1RE_0LD0RE_1RF0LG_1LG0RA_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LB_1LD1LE_0RD0LE_1LF0RG_1RG0LA_---0RA") dfa_19 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_053_89 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RE_0LA0LC_1RB1RF_1RG1LD_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LE_0RA0RC_1LB1LF_1LG1RD_---1LE") dfa_20 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_90 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD1RE_0LA0LE_1LD0RF_1RG1RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD1LE_0RA0RE_1RD0LF_1LG1LA_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_91 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA1LD_1RB1LG_---1RF_1RG1LB_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_0RA1RD_1LB1RG_---1LF_1LG1RB_1LA0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_92 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA1LD_1RE1LG_---1RF_1RG1LB_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_0RA1RD_1LE1RG_---1LF_1LG1RB_1LA0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_93 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LB0LA_1RF0RA_0RG0RA_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RB0RA_1LF0LA_0LG0LA_---1LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_94 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LB0LA_1RF0RA_0RG0RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RB0RA_1LF0LA_0LG0LD_---1LB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_95 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LB0LA_1RF0RA_1RG0RA_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RB0RA_1LF0LA_1LG0LA_---0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_053_96 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LB0LA_1RF0RA_1RG0RA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RB0RA_1LF0LA_1LG0LA_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_053_97 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LB0LA_1RF0RA_1RG0RD_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RB0RA_1LF0LA_1LG0LD_---0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_98 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LC0RG_---1RF_1RE0RD_1RC1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_1RC0LG_---1LF_1LE0LD_1LC1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_053_99 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1LA0LC_0LF1RB_0LF0LG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1RA0RC_0RF1LB_0RF0RG_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
