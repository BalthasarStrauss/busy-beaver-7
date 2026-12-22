(* FAR7_066.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 66/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 3%uint63); (12%uint63, 15%uint63); (14%uint63, 4%uint63); (16%uint63, 5%uint63); (17%uint63, 6%uint63); (18%uint63, 7%uint63); (19%uint63, 8%uint63); (20%uint63, 9%uint63); (21%uint63, 10%uint63); (22%uint63, 11%uint63); (22%uint63, 11%uint63); (25%uint63, 27%uint63); (23%uint63, 28%uint63); (24%uint63, 30%uint63); (13%uint63, 3%uint63); (26%uint63, 33%uint63); (29%uint63, 36%uint63); (31%uint63, 37%uint63); (32%uint63, 38%uint63); (34%uint63, 40%uint63); (35%uint63, 41%uint63); (35%uint63, 41%uint63); (39%uint63, 49%uint63); (42%uint63, 51%uint63); (55%uint63, 47%uint63); (43%uint63, 52%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (44%uint63, 59%uint63); (13%uint63, 3%uint63); (45%uint63, 60%uint63); (46%uint63, 61%uint63); (13%uint63, 3%uint63); (48%uint63, 62%uint63); (48%uint63, 62%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (55%uint63, 50%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (55%uint63, 53%uint63); (55%uint63, 54%uint63); (55%uint63, 56%uint63); (55%uint63, 57%uint63); (55%uint63, 58%uint63); (13%uint63, 3%uint63); (55%uint63, 58%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (55%uint63, 47%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (13%uint63, 3%uint63); (26%uint63, 33%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 40%uint63); (11%uint63, 42%uint63); (11%uint63, 43%uint63); (11%uint63, 44%uint63); (11%uint63, 54%uint63); (11%uint63, 58%uint63); (11%uint63, 61%uint63); (11%uint63, 61%uint63); (11%uint63, 61%uint63); (11%uint63, 61%uint63); (20%uint63, 10%uint63); (19%uint63, 21%uint63); (19%uint63, 21%uint63); (15%uint63, 32%uint63); (15%uint63, 33%uint63); (15%uint63, 34%uint63); (15%uint63, 36%uint63); (17%uint63, 46%uint63); (15%uint63, 51%uint63); (17%uint63, 48%uint63); (17%uint63, 50%uint63); (16%uint63, 28%uint63); (16%uint63, 30%uint63); (16%uint63, 31%uint63); (17%uint63, 50%uint63); (16%uint63, 35%uint63); (14%uint63, 24%uint63); (14%uint63, 25%uint63); (14%uint63, 26%uint63); (12%uint63, 45%uint63); (14%uint63, 27%uint63); (12%uint63, 47%uint63); (12%uint63, 49%uint63); (12%uint63, 53%uint63); (13%uint63, 37%uint63); (18%uint63, 22%uint63); (13%uint63, 38%uint63); (18%uint63, 23%uint63); (13%uint63, 39%uint63); (18%uint63, 23%uint63); (16%uint63, 35%uint63); (14%uint63, 29%uint63); (13%uint63, 41%uint63); (12%uint63, 56%uint63); (15%uint63, 51%uint63); (13%uint63, 52%uint63); (14%uint63, 55%uint63); (12%uint63, 60%uint63); (14%uint63, 55%uint63); (13%uint63, 57%uint63); (12%uint63, 62%uint63); (13%uint63, 59%uint63); (13%uint63, 59%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (45%uint63, 4%uint63); (46%uint63, 4%uint63); (47%uint63, 4%uint63); (51%uint63, 4%uint63); (53%uint63, 4%uint63); (54%uint63, 4%uint63); (54%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (13%uint63, 36%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 52%uint63); (12%uint63, 44%uint63); (11%uint63, 57%uint63); (11%uint63, 57%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (12%uint63, 44%uint63); (17%uint63, 62%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (17%uint63, 63%uint63); (18%uint63, 55%uint63); (18%uint63, 56%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (41%uint63, 62%uint63); (42%uint63, 62%uint63); (43%uint63, 62%uint63); (47%uint63, 62%uint63); (49%uint63, 62%uint63); (50%uint63, 62%uint63); (50%uint63, 62%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (11%uint63, 54%uint63); (13%uint63, 36%uint63); (11%uint63, 58%uint63); (11%uint63, 58%uint63); (12%uint63, 44%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 48%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (12%uint63, 48%uint63); (63%uint63, 7%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (15%uint63, 5%uint63); (11%uint63, 27%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (36%uint63, 21%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (22%uint63, 58%uint63); (39%uint63, 45%uint63); (42%uint63, 49%uint63); (43%uint63, 50%uint63); (44%uint63, 51%uint63); (46%uint63, 52%uint63); (47%uint63, 53%uint63); (48%uint63, 54%uint63); (48%uint63, 54%uint63); (23%uint63, 58%uint63); (24%uint63, 58%uint63); (25%uint63, 58%uint63); (26%uint63, 58%uint63); (27%uint63, 58%uint63); (28%uint63, 58%uint63); (36%uint63, 30%uint63); (36%uint63, 31%uint63); (60%uint63, 58%uint63); (36%uint63, 32%uint63); (29%uint63, 58%uint63); (29%uint63, 58%uint63); (36%uint63, 33%uint63); (36%uint63, 34%uint63); (36%uint63, 35%uint63); (60%uint63, 58%uint63); (36%uint63, 40%uint63); (36%uint63, 41%uint63); (36%uint63, 41%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (60%uint63, 58%uint63); (14%uint63, 59%uint63); (19%uint63, 63%uint63); (16%uint63, 6%uint63); (13%uint63, 55%uint63); (15%uint63, 57%uint63); (39%uint63, 45%uint63); (18%uint63, 56%uint63); (14%uint63, 59%uint63); (20%uint63, 10%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (13%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 10%uint63); (25%uint63, 12%uint63); (14%uint63, 48%uint63); (27%uint63, 34%uint63); (28%uint63, 40%uint63); (33%uint63, 41%uint63); (35%uint63, 42%uint63); (36%uint63, 43%uint63); (37%uint63, 44%uint63); (38%uint63, 45%uint63); (39%uint63, 46%uint63); (39%uint63, 46%uint63); (15%uint63, 48%uint63); (16%uint63, 48%uint63); (17%uint63, 48%uint63); (25%uint63, 22%uint63); (18%uint63, 48%uint63); (25%uint63, 23%uint63); (25%uint63, 24%uint63); (19%uint63, 48%uint63); (20%uint63, 48%uint63); (21%uint63, 48%uint63); (21%uint63, 48%uint63); (25%uint63, 26%uint63); (54%uint63, 53%uint63); (25%uint63, 29%uint63); (25%uint63, 30%uint63); (25%uint63, 31%uint63); (25%uint63, 32%uint63); (25%uint63, 32%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (54%uint63, 57%uint63); (13%uint63, 49%uint63); (13%uint63, 50%uint63); (13%uint63, 51%uint63); (13%uint63, 47%uint63); (13%uint63, 59%uint63); (13%uint63, 10%uint63); (13%uint63, 50%uint63); (28%uint63, 40%uint63); (13%uint63, 52%uint63); (13%uint63, 62%uint63); (13%uint63, 50%uint63); (13%uint63, 56%uint63); (13%uint63, 55%uint63); (28%uint63, 40%uint63); (13%uint63, 62%uint63); (13%uint63, 59%uint63); (60%uint63, 53%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 2%uint63); (13%uint63, 3%uint63); (13%uint63, 4%uint63); (13%uint63, 5%uint63); (13%uint63, 6%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (13%uint63, 9%uint63); (13%uint63, 10%uint63); (13%uint63, 10%uint63); (22%uint63, 12%uint63); (14%uint63, 47%uint63); (23%uint63, 34%uint63); (24%uint63, 40%uint63); (28%uint63, 41%uint63); (29%uint63, 42%uint63); (30%uint63, 43%uint63); (35%uint63, 44%uint63); (36%uint63, 45%uint63); (37%uint63, 46%uint63); (37%uint63, 46%uint63); (22%uint63, 25%uint63); (22%uint63, 26%uint63); (22%uint63, 27%uint63); (15%uint63, 47%uint63); (16%uint63, 47%uint63); (17%uint63, 47%uint63); (22%uint63, 31%uint63); (22%uint63, 32%uint63); (22%uint63, 33%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (20%uint63, 47%uint63); (56%uint63, 54%uint63); (22%uint63, 38%uint63); (22%uint63, 39%uint63); (22%uint63, 39%uint63); (21%uint63, 47%uint63); (21%uint63, 47%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (13%uint63, 48%uint63); (13%uint63, 49%uint63); (13%uint63, 51%uint63); (13%uint63, 10%uint63); (13%uint63, 55%uint63); (13%uint63, 53%uint63); (13%uint63, 50%uint63); (13%uint63, 58%uint63); (13%uint63, 52%uint63); (24%uint63, 40%uint63); (13%uint63, 60%uint63); (13%uint63, 61%uint63); (24%uint63, 40%uint63); (13%uint63, 61%uint63); (13%uint63, 62%uint63); (13%uint63, 55%uint63); (24%uint63, 40%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (20%uint63, 30%uint63); (12%uint63, 3%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 4%uint63); (12%uint63, 5%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (13%uint63, 3%uint63); (12%uint63, 11%uint63); (14%uint63, 3%uint63); (15%uint63, 3%uint63); (16%uint63, 3%uint63); (17%uint63, 3%uint63); (18%uint63, 3%uint63); (19%uint63, 3%uint63); (21%uint63, 3%uint63); (21%uint63, 3%uint63); (55%uint63, 31%uint63); (56%uint63, 32%uint63); (57%uint63, 33%uint63); (59%uint63, 34%uint63); (61%uint63, 35%uint63); (62%uint63, 36%uint63); (62%uint63, 37%uint63); (62%uint63, 38%uint63); (62%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (49%uint63, 30%uint63); (51%uint63, 30%uint63); (51%uint63, 30%uint63); (12%uint63, 45%uint63); (54%uint63, 3%uint63); (12%uint63, 46%uint63); (54%uint63, 3%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 11%uint63); (58%uint63, 3%uint63); (60%uint63, 3%uint63); (63%uint63, 3%uint63); (12%uint63, 39%uint63); (63%uint63, 3%uint63); (12%uint63, 40%uint63); (63%uint63, 3%uint63); (63%uint63, 3%uint63); (12%uint63, 41%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 34%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (48%uint63, 4%uint63); (49%uint63, 4%uint63); (50%uint63, 4%uint63); (53%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (56%uint63, 4%uint63); (57%uint63, 4%uint63); (57%uint63, 4%uint63); (13%uint63, 33%uint63); (13%uint63, 37%uint63); (13%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 39%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 47%uint63); (19%uint63, 9%uint63); (19%uint63, 9%uint63); (11%uint63, 54%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (11%uint63, 55%uint63); (11%uint63, 55%uint63); (11%uint63, 27%uint63); (11%uint63, 27%uint63); (11%uint63, 27%uint63); (58%uint63, 7%uint63); (59%uint63, 7%uint63); (60%uint63, 7%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (12%uint63, 37%uint63); (12%uint63, 38%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (12%uint63, 40%uint63); (48%uint63, 4%uint63); (49%uint63, 4%uint63); (50%uint63, 4%uint63); (52%uint63, 4%uint63); (54%uint63, 4%uint63); (55%uint63, 4%uint63); (55%uint63, 4%uint63); (13%uint63, 30%uint63); (13%uint63, 31%uint63); (13%uint63, 32%uint63); (13%uint63, 33%uint63); (13%uint63, 34%uint63); (13%uint63, 35%uint63); (13%uint63, 36%uint63); (13%uint63, 36%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (11%uint63, 45%uint63); (11%uint63, 46%uint63); (11%uint63, 47%uint63); (12%uint63, 44%uint63); (11%uint63, 51%uint63); (12%uint63, 44%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (63%uint63, 7%uint63); (62%uint63, 9%uint63); (62%uint63, 9%uint63); (11%uint63, 29%uint63); (11%uint63, 27%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_066_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_0LA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_0RA1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_0RA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_0LA1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_0RB1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_0LB1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_0RC1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_0LC1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1LA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1RA1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1LD1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1RD1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1LE1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1RE1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1RA1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1LA1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1RB1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1LB1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1RC1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1LC1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LE0LD_1RF0LB_1RD1RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1RD_1RE0RD_1LF0RB_1LD1LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RF1LD_1RF0LE_0LD1LB_0RE0RG_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LF1RD_1LF0RE_0RD1RB_0LE0LG_---1RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RF1LD_1RF0LE_0LD1LB_0RE1RG_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LF1RD_1LF0RE_0RD1RB_0LE1LG_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RF1LD_1RF0LE_0LD1LB_1RG1RB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LF1RD_1LF0RE_0RD1RB_1LG1LB_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RG1LD_1RF0LE_0LD1LB_0RE---_1RF1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LG1RD_1LF0RE_0RD1RB_0LE---_1LF1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_15 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RG1RD_1LE0LB_1LF0LE_1LA0LB_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LG1LD_1RE0RB_1RF0RE_1RA0RB_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_16 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1RD_0RB---_0LF0RC_0LA0LG_1LE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LE_0LG1LD_0LB---_0RF0LC_0RA0RG_1RE0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_17 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LD1LD_1LB0LE_0LC0LB_1RG1RB_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LF_0RD1RD_1RB0RE_0RC0RB_1LG1LB_1LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_18 : ~halts (TM_from_str "1RB1RC_1LA0RG_---0RD_1RE0LA_1LF0LF_1RA1LE_0LG0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA0LG_---0LD_1LE0RA_1RF0RF_1LA1RE_0RG0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_19 : ~halts (TM_from_str "1RB1RC_1LA1LA_1RE1RD_0RC---_0RF0LB_1RG0LG_1LF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA1RA_1LE1LD_0LC---_0LF0RB_1LG0RG_1RF1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_20 : ~halts (TM_from_str "1RB1RC_1LA1RD_1RG0RB_1LE1LC_1LF0LD_1RA1LE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA1LD_1LG0LB_1RE1RC_1RF0RD_1LA1RE_---0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_21 : ~halts (TM_from_str "1RB1RC_1LA1RG_---1LD_1RD0LE_1LF0LF_0LD0LB_0LG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA1LG_---1RD_1LD0RE_1RF0RF_0RD0RB_0RG0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_22 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_0LC0RA_0LB0LF_0LC0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_0RC0LA_0RB0RF_0RC0RD_1LA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_23 : ~halts (TM_from_str "1RB1RC_1LB0LC_0RD0LE_1RA0RF_0LF0RA_1RG0LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RB0RC_0LD0RE_1LA0LF_0RF0LA_1LG0RA_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_24 : ~halts (TM_from_str "1RB1RC_1LB1RA_1RD0RB_1LE1RG_1LC1LF_0LA0LE_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RB1LA_1LD0LB_1RE1LG_1RC1RF_0RA0RE_0RF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_25 : ~halts (TM_from_str "1RB1RC_1LC---_0RD1RA_1LE0RD_0LF1LG_0LA0LG_0RC1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC---_0LD1LA_1RE0LD_0RF1RG_0RA0RG_0LC1RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_26 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1RC1LE_0LD0LC_0RG1RG_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1LC1RE_0RD0RC_0LG1LG_0RA0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_27 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA1LD_1LB0RE_---1RF_1LF1RG_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA1RD_1RB0LE_---1LF_1RF1LG_1LD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_28 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA1LD_1LB0RE_---1RF_1RC1RG_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA1RD_1RB0LE_---1LF_1LC1LG_1LD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_29 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA1LD_1LB0RE_---1RF_1RC1RG_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA1RD_1RB0LE_---1LF_1LC1LG_1LD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_30 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA1LD_1LB0RE_---1RF_1RG0LE_1RD1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA1RD_1RB0LE_---1LF_1LG0RE_1LD1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_31 : ~halts (TM_from_str "1RB1RC_1LC0LC_0LD0LB_1RD0RE_1RF---_1LG1LF_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RC_0RD0RB_1LD0LE_1LF---_1RG1RF_0LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_32 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1LE1LB_1RF1RG_0RG0RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1RE1RB_1LF1LG_0LG0LF_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_33 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_---1RG_1LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_---1LG_1RB0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_34 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_---1RG_1LB1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_---1LG_1RB1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_35 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_---1RG_1LG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_---1LG_1RG0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_36 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_---1RG_1RG0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_---1LG_1LG0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_37 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_---1RG_1RG1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_---1LG_1LG1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_38 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_0RF0RE_1LG1RF_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_0LF0LE_1RG1LF_---0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_39 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RE1LB_1RF0RE_---1RG_1LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LE1RB_1LF0LE_---1LG_1RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_40 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_---1LE_1RA0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_---1RE_1LA0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_41 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RF0LD_1LA0LE_1RC1LD_0LF1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1LF0RD_1RA0RE_1LC1RD_0RF1LG_0LA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_42 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RF0LD_1LA0LE_1RC1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RD_1LF0RD_1RA0RE_1LC1RD_0LA1LG_0LA---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_43 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA0LD_0LB0RD_1RC0RF_1RG---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA0RD_0RB0LD_1LC0LF_1LG---_0LA0LE") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_44 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA0LD_0LB1LC_1RC0RF_1RG---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA0RD_0RB1RC_1LC0LF_1LG---_0LA0LE") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_066_45 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA0LD_0LB1LC_1RC0RF_1RG---_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA0RD_0RB1RC_1LC0LF_1LG---_0LA1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_46 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RF1RD_1RA0LE_---1RF_1LB0RG_0RE1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LF1LD_1LA0RE_---1LF_1RB0LG_0LE1LD") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_47 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0RD_1RE1LD_---0RB_1LD1LG_1LF1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0LD_1LE1RD_---0LB_1RD1RG_1RF1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_48 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF0LD_1LE1LD_1LB0LB_1RG1LA_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF0RD_1RE1RD_1RB0RB_1LG1RA_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_49 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RD0LC_0LE0RG_1RA1LF_0LE0LB_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LD0RC_0RE0LG_1LA1RF_0RE0RB_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_50 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LE1LA_1LB1LG_---0LE_1RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF0RD_1RE1RA_1RB1RG_---0RE_1LC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_51 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LE1LA_1LB1LG_---0LE_1RD0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF0RD_1RE1RA_1RB1RG_---0RE_1LD0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_52 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF1RD_1RG1LE_1RD1LF_0LE0LB_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF1LD_1LG1RE_1LD1RF_0RE0RB_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_53 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF1RD_1RG1LE_1RD1LF_0LE0LB_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF1LD_1LG1RE_1LD1RF_0RE0RB_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_54 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RG1LD_1RE0LB_---1RF_0RD1LG_0RB0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LG1RD_1LE0RB_---1LF_0LD1RG_0LB0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_55 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RA1RD_0RB1RE_0LF0RG_1LB0LE_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LB_1LA1LD_0LB1LE_0RF0LG_1RB0RE_1RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_56 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RG1LD_0RA0LE_1LF1LB_1LA0RD_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LB_1LG1RD_0LA0RE_1RF1RB_1RA0LD_---1LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_57 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RE0RD_0RF1LE_1LF0RA_0RG0LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LC_1LE0LD_0LF1RE_1RF0LA_0LG0RE_---0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_58 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LF0RD_1LE1RD_1RG0LB_0LD0RB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0RF0LD_1RE1LD_1LG0RB_0RD0LB_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_59 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RD0LC_1LB1RD_---0RF_0LA1RG_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LD0RC_1RB1LD_---0LF_0RA1LG_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_60 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RD0LC_1LB1RD_---0RF_1LD1RG_1RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LD0RC_1RB1LD_---0LF_1RD1LG_1LA0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_61 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RE0LD_0LB0LG_1RA0RF_1LA---_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LE0RD_0RB0RG_1LA0LF_1RA---_1RD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_62 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RE0LD_0LB0LG_1RA1RF_0LA---_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LE0RD_0RB0RG_1LA1LF_0RA---_1RD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_63 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RE0LD_0LB0LG_1RA1RF_0RE---_1LD0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LE0RD_0RB0RG_1LA1LF_0LE---_1RD0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_64 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RG1LD_0LE0LF_1RA1RE_1LA0LB_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LG1RD_0RE0RF_1LA1LE_1RA0RB_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_65 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB0LD_1LB0LG_1RF1RA_0RD---_1LA0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LB0RD_1RB0RG_1LF1LA_0LD---_1RA0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_66 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB0LD_1LB0LG_1RF1RA_0RD---_1LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LB0RD_1RB0RG_1LF1LA_0LD---_1RA0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_67 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB1LD_0LB0LC_1RF0LB_---1RG_1RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LB1RD_0RB0RC_1LF0RB_---1LG_1LF1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_68 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB1LD_0LB0LC_1RF0LG_---1RE_1RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LB1RD_0RB0RC_1LF0RG_---1LE_1LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_69 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LE0LD_0LC1LC_1RA0RG_1RG---_1RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0RE0RD_0RC1RC_1LA0LG_1LG---_1LE1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_70 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LE1LD_0LC0LB_1RE0RA_0RG1LE_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0RE1RD_0RC0RB_1LE0LA_0LG1RE_---0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_71 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_0LE1LD_1LA0RA_0RA0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG0RD_0RE1RD_1RA0LA_0LA0RD_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_72 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_0LE1LD_1LA0RA_0RA0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG0RD_0RE1RD_1RA0LA_0LA0RD_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_73 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_0LE1LD_1LA0RG_0RA0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG0RD_0RE1RD_1RA0LG_0LA0RD_0RF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_74 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_0LE1LD_1LA0RG_0RA0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG0RD_0RE1RD_1RA0LG_0LA0RD_1LB---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_75 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RG0LD_0LE1LD_1LA0RA_0RA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LG0RD_0RE1RD_1RA0LA_0LA0RD_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_76 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RG0LD_0LE1LD_1LA0RA_0RA0LG_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LG0RD_0RE1RD_1RA0LA_0LA0RG_0RE---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_77 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0RG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_78 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE0LC_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE0RC_1LF0RC_0LA0LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_79 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE0LC_1RF1LF_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE0RC_1LF1RF_0LA0LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_80 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0RG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_81 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE0LC_1RF1RC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE0RC_1LF1LC_0LA0LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_82 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0LG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0RG_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_83 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LB_0LE1RD_1RF0LC_0RA0RA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RB_0RE1LD_1LF0RC_0LA0LA_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_84 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE1LD_0LB1LA_---1RF_0RA0RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE1RD_0RB1RA_---1LF_0LA0LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_85 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE1LD_0LB1LA_---1RF_1RB0RG_1LD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE1RD_0RB1RA_---1LF_1LB0LG_1RD0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_86 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD1LC_1RA0LE_0LB1LF_0LD0LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD1RC_1LA0RE_0RB1RF_0RD0RD_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_87 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD1LC_1RA0LE_0LB1LF_0LD0RE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD1RC_1LA0RE_0RB1RF_0RD0LE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_88 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD1LC_1RA0LE_0LB1LF_1RE0LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD1RC_1LA0RE_0RB1RF_1LE0RD_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_066_89 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0RD_---0RB_1LF0LE_0LG0LF_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0LD_---0LB_1RF0RE_0RG0RF_1LA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_90 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RF0LD_1LA0LE_1RC1LD_0LF1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RA_1LF0RD_1RA0RE_1LC1RD_0RF1LG_0LA---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_066_91 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RF0LD_1LA0LE_1RC1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RA_1LF0RD_1RA0RE_1LC1RD_0LA1LG_0LA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_92 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD0LB_1RE0RG_---0RF_1LA1RD_0LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD0RB_1LE0LG_---0LF_1RA1LD_0RC0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_93 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD0LB_1RE1RF_1LD0RD_0RG1RA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD0RB_1LE1LF_1RD0LD_0LG1LA_---0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_94 : ~halts (TM_from_str "1RB1RC_1LC1LD_0LF0LD_1RE1LB_1RA0RG_1RD1RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_0RF0RD_1LE1RB_1LA0LG_1LD1LE_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_95 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LF0LD_1RE1LB_1RA0RF_1RG0RC_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1RF0RD_1LE1RB_1LA0LF_1LG0LC_---0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_96 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LF0LD_1RE1LB_1RA0RF_1RG0RC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1RF0RD_1LE1RB_1LA0LF_1LG0LC_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_97 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_0LB0RE_0RB1RF_0RG---_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_0RB0LE_0LB1LF_0LG---_0LC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_066_98 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_0LB0RE_1LF1RF_0RG---_0RC0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_0RB0LE_1RF1LF_0LG---_0LC0LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_066_99 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_1RE1LB_1LB0RF_---0RG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_1LE1RB_1RB0LF_---0LG_0LE0RB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
