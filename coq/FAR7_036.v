(* FAR7_036.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 36/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (46%uint63, 24%uint63); (46%uint63, 28%uint63); (46%uint63, 31%uint63); (46%uint63, 35%uint63); (46%uint63, 41%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (34%uint63, 22%uint63); (63%uint63, 23%uint63); (14%uint63, 29%uint63); (44%uint63, 25%uint63); (63%uint63, 27%uint63); (52%uint63, 39%uint63); (14%uint63, 36%uint63); (56%uint63, 30%uint63); (15%uint63, 43%uint63); (63%uint63, 32%uint63); (56%uint63, 33%uint63); (14%uint63, 40%uint63); (63%uint63, 37%uint63); (46%uint63, 48%uint63); (56%uint63, 38%uint63); (15%uint63, 54%uint63); (14%uint63, 45%uint63); (63%uint63, 42%uint63); (34%uint63, 47%uint63); (15%uint63, 62%uint63); (56%uint63, 49%uint63); (14%uint63, 50%uint63); (16%uint63, 53%uint63); (46%uint63, 60%uint63); (15%uint63, 62%uint63); (52%uint63, 57%uint63); (63%uint63, 51%uint63); (44%uint63, 25%uint63); (63%uint63, 55%uint63); (15%uint63, 62%uint63); (14%uint63, 29%uint63); (52%uint63, 39%uint63); (17%uint63, 7%uint63); (16%uint63, 58%uint63); (14%uint63, 59%uint63); (46%uint63, 60%uint63); (34%uint63, 47%uint63); (17%uint63, 7%uint63); (15%uint63, 62%uint63); (44%uint63, 25%uint63); (56%uint63, 49%uint63); (16%uint63, 58%uint63); (46%uint63, 28%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (48%uint63, 23%uint63); (48%uint63, 26%uint63); (48%uint63, 28%uint63); (48%uint63, 34%uint63); (48%uint63, 43%uint63); (48%uint63, 43%uint63); (48%uint63, 43%uint63); (48%uint63, 43%uint63); (48%uint63, 43%uint63); (40%uint63, 22%uint63); (13%uint63, 24%uint63); (47%uint63, 25%uint63); (14%uint63, 30%uint63); (13%uint63, 27%uint63); (53%uint63, 31%uint63); (14%uint63, 35%uint63); (63%uint63, 33%uint63); (55%uint63, 42%uint63); (15%uint63, 38%uint63); (13%uint63, 32%uint63); (14%uint63, 39%uint63); (13%uint63, 36%uint63); (63%uint63, 37%uint63); (15%uint63, 46%uint63); (14%uint63, 41%uint63); (13%uint63, 44%uint63); (16%uint63, 52%uint63); (15%uint63, 51%uint63); (48%uint63, 60%uint63); (15%uint63, 54%uint63); (40%uint63, 45%uint63); (63%uint63, 49%uint63); (14%uint63, 50%uint63); (13%uint63, 62%uint63); (16%uint63, 61%uint63); (48%uint63, 60%uint63); (55%uint63, 57%uint63); (13%uint63, 56%uint63); (15%uint63, 54%uint63); (16%uint63, 61%uint63); (17%uint63, 7%uint63); (48%uint63, 60%uint63); (16%uint63, 61%uint63); (55%uint63, 42%uint63); (14%uint63, 50%uint63); (40%uint63, 45%uint63); (13%uint63, 56%uint63); (13%uint63, 27%uint63); (47%uint63, 59%uint63); (17%uint63, 7%uint63); (14%uint63, 30%uint63); (48%uint63, 60%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (28%uint63, 21%uint63); (47%uint63, 23%uint63); (47%uint63, 25%uint63); (47%uint63, 27%uint63); (47%uint63, 29%uint63); (47%uint63, 34%uint63); (47%uint63, 51%uint63); (47%uint63, 51%uint63); (47%uint63, 51%uint63); (47%uint63, 51%uint63); (40%uint63, 22%uint63); (61%uint63, 24%uint63); (50%uint63, 26%uint63); (14%uint63, 31%uint63); (63%uint63, 32%uint63); (61%uint63, 30%uint63); (63%uint63, 35%uint63); (53%uint63, 39%uint63); (63%uint63, 38%uint63); (14%uint63, 33%uint63); (15%uint63, 44%uint63); (61%uint63, 36%uint63); (15%uint63, 49%uint63); (63%uint63, 46%uint63); (61%uint63, 43%uint63); (14%uint63, 37%uint63); (15%uint63, 59%uint63); (61%uint63, 45%uint63); (40%uint63, 42%uint63); (47%uint63, 52%uint63); (15%uint63, 59%uint63); (61%uint63, 55%uint63); (14%uint63, 41%uint63); (16%uint63, 56%uint63); (14%uint63, 48%uint63); (61%uint63, 54%uint63); (53%uint63, 57%uint63); (15%uint63, 59%uint63); (16%uint63, 56%uint63); (47%uint63, 62%uint63); (63%uint63, 60%uint63); (50%uint63, 26%uint63); (53%uint63, 39%uint63); (14%uint63, 58%uint63); (14%uint63, 31%uint63); (17%uint63, 7%uint63); (40%uint63, 42%uint63); (15%uint63, 59%uint63); (16%uint63, 56%uint63); (61%uint63, 54%uint63); (47%uint63, 25%uint63); (50%uint63, 26%uint63); (47%uint63, 62%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 26%uint63); (46%uint63, 30%uint63); (46%uint63, 33%uint63); (46%uint63, 37%uint63); (46%uint63, 51%uint63); (46%uint63, 56%uint63); (46%uint63, 61%uint63); (46%uint63, 61%uint63); (50%uint63, 22%uint63); (13%uint63, 24%uint63); (58%uint63, 25%uint63); (14%uint63, 32%uint63); (13%uint63, 27%uint63); (58%uint63, 28%uint63); (14%uint63, 36%uint63); (13%uint63, 31%uint63); (52%uint63, 43%uint63); (58%uint63, 34%uint63); (14%uint63, 42%uint63); (15%uint63, 41%uint63); (58%uint63, 35%uint63); (13%uint63, 38%uint63); (13%uint63, 40%uint63); (15%uint63, 49%uint63); (58%uint63, 39%uint63); (14%uint63, 47%uint63); (13%uint63, 45%uint63); (14%uint63, 53%uint63); (16%uint63, 59%uint63); (15%uint63, 57%uint63); (50%uint63, 54%uint63); (13%uint63, 55%uint63); (14%uint63, 63%uint63); (52%uint63, 43%uint63); (15%uint63, 57%uint63); (13%uint63, 55%uint63); (16%uint63, 59%uint63); (46%uint63, 60%uint63); (58%uint63, 44%uint63); (52%uint63, 43%uint63); (15%uint63, 57%uint63); (13%uint63, 24%uint63); (14%uint63, 63%uint63); (58%uint63, 48%uint63); (16%uint63, 59%uint63); (46%uint63, 60%uint63); (17%uint63, 62%uint63); (58%uint63, 25%uint63); (58%uint63, 48%uint63); (18%uint63, 8%uint63); (15%uint63, 57%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 26%uint63); (46%uint63, 32%uint63); (46%uint63, 35%uint63); (46%uint63, 43%uint63); (46%uint63, 43%uint63); (46%uint63, 43%uint63); (46%uint63, 43%uint63); (46%uint63, 43%uint63); (53%uint63, 22%uint63); (50%uint63, 24%uint63); (53%uint63, 25%uint63); (14%uint63, 28%uint63); (52%uint63, 31%uint63); (53%uint63, 27%uint63); (57%uint63, 37%uint63); (15%uint63, 39%uint63); (54%uint63, 42%uint63); (15%uint63, 41%uint63); (14%uint63, 30%uint63); (53%uint63, 33%uint63); (57%uint63, 45%uint63); (15%uint63, 49%uint63); (53%uint63, 36%uint63); (57%uint63, 47%uint63); (14%uint63, 34%uint63); (15%uint63, 55%uint63); (16%uint63, 59%uint63); (15%uint63, 56%uint63); (16%uint63, 61%uint63); (53%uint63, 51%uint63); (53%uint63, 44%uint63); (57%uint63, 62%uint63); (14%uint63, 38%uint63); (54%uint63, 60%uint63); (14%uint63, 40%uint63); (15%uint63, 56%uint63); (16%uint63, 61%uint63); (46%uint63, 26%uint63); (50%uint63, 24%uint63); (46%uint63, 26%uint63); (46%uint63, 23%uint63); (54%uint63, 42%uint63); (16%uint63, 61%uint63); (16%uint63, 61%uint63); (46%uint63, 26%uint63); (57%uint63, 62%uint63); (17%uint63, 7%uint63); (53%uint63, 51%uint63); (17%uint63, 7%uint63); (14%uint63, 48%uint63); (57%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (63%uint63, 24%uint63); (16%uint63, 48%uint63); (19%uint63, 45%uint63); (14%uint63, 47%uint63); (12%uint63, 36%uint63); (14%uint63, 50%uint63); (14%uint63, 52%uint63); (14%uint63, 54%uint63); (14%uint63, 56%uint63); (14%uint63, 58%uint63); (14%uint63, 58%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (16%uint63, 48%uint63); (19%uint63, 45%uint63); (13%uint63, 23%uint63); (18%uint63, 22%uint63); (12%uint63, 49%uint63); (12%uint63, 51%uint63); (12%uint63, 53%uint63); (12%uint63, 55%uint63); (12%uint63, 57%uint63); (12%uint63, 59%uint63); (12%uint63, 60%uint63); (20%uint63, 10%uint63); (12%uint63, 60%uint63); (15%uint63, 21%uint63); (17%uint63, 37%uint63); (13%uint63, 25%uint63); (15%uint63, 31%uint63); (13%uint63, 26%uint63); (15%uint63, 32%uint63); (13%uint63, 27%uint63); (15%uint63, 33%uint63); (13%uint63, 28%uint63); (15%uint63, 34%uint63); (13%uint63, 29%uint63); (15%uint63, 34%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (18%uint63, 35%uint63); (18%uint63, 35%uint63); (63%uint63, 38%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 21%uint63); (30%uint63, 3%uint63); (12%uint63, 22%uint63); (13%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 25%uint63); (17%uint63, 26%uint63); (18%uint63, 27%uint63); (31%uint63, 4%uint63); (19%uint63, 28%uint63); (20%uint63, 29%uint63); (32%uint63, 5%uint63); (33%uint63, 6%uint63); (20%uint63, 29%uint63); (34%uint63, 7%uint63); (35%uint63, 8%uint63); (36%uint63, 10%uint63); (37%uint63, 11%uint63); (38%uint63, 14%uint63); (38%uint63, 14%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (40%uint63, 48%uint63); (30%uint63, 60%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (30%uint63, 62%uint63); (33%uint63, 6%uint63); (31%uint63, 46%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (33%uint63, 6%uint63); (39%uint63, 23%uint63); (35%uint63, 8%uint63); (40%uint63, 49%uint63); (40%uint63, 54%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (35%uint63, 8%uint63); (17%uint63, 26%uint63); (40%uint63, 58%uint63); (20%uint63, 29%uint63); (17%uint63, 26%uint63); (17%uint63, 26%uint63); (40%uint63, 59%uint63); (40%uint63, 63%uint63); (12%uint63, 22%uint63); (17%uint63, 26%uint63); (12%uint63, 22%uint63); (40%uint63, 63%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 24%uint63); (46%uint63, 30%uint63); (46%uint63, 33%uint63); (46%uint63, 39%uint63); (46%uint63, 59%uint63); (46%uint63, 59%uint63); (46%uint63, 59%uint63); (46%uint63, 59%uint63); (48%uint63, 22%uint63); (51%uint63, 26%uint63); (55%uint63, 25%uint63); (62%uint63, 27%uint63); (53%uint63, 31%uint63); (14%uint63, 28%uint63); (57%uint63, 37%uint63); (15%uint63, 41%uint63); (54%uint63, 43%uint63); (62%uint63, 34%uint63); (14%uint63, 32%uint63); (15%uint63, 44%uint63); (62%uint63, 36%uint63); (57%uint63, 45%uint63); (15%uint63, 52%uint63); (57%uint63, 47%uint63); (14%uint63, 35%uint63); (15%uint63, 58%uint63); (62%uint63, 42%uint63); (15%uint63, 63%uint63); (16%uint63, 61%uint63); (57%uint63, 56%uint63); (48%uint63, 49%uint63); (16%uint63, 61%uint63); (14%uint63, 38%uint63); (54%uint63, 60%uint63); (14%uint63, 40%uint63); (46%uint63, 23%uint63); (51%uint63, 26%uint63); (15%uint63, 63%uint63); (46%uint63, 24%uint63); (16%uint63, 61%uint63); (46%uint63, 24%uint63); (54%uint63, 43%uint63); (46%uint63, 23%uint63); (14%uint63, 50%uint63); (46%uint63, 24%uint63); (16%uint63, 61%uint63); (62%uint63, 42%uint63); (48%uint63, 49%uint63); (17%uint63, 7%uint63); (46%uint63, 23%uint63); (16%uint63, 61%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (29%uint63, 21%uint63); (46%uint63, 23%uint63); (46%uint63, 26%uint63); (46%uint63, 28%uint63); (46%uint63, 31%uint63); (46%uint63, 34%uint63); (46%uint63, 52%uint63); (46%uint63, 60%uint63); (46%uint63, 62%uint63); (46%uint63, 62%uint63); (40%uint63, 22%uint63); (61%uint63, 24%uint63); (48%uint63, 25%uint63); (14%uint63, 32%uint63); (61%uint63, 27%uint63); (63%uint63, 30%uint63); (14%uint63, 36%uint63); (63%uint63, 33%uint63); (54%uint63, 38%uint63); (61%uint63, 37%uint63); (63%uint63, 35%uint63); (15%uint63, 39%uint63); (61%uint63, 42%uint63); (63%uint63, 41%uint63); (61%uint63, 47%uint63); (15%uint63, 43%uint63); (14%uint63, 45%uint63); (40%uint63, 44%uint63); (16%uint63, 6%uint63); (46%uint63, 57%uint63); (61%uint63, 50%uint63); (14%uint63, 49%uint63); (16%uint63, 6%uint63); (61%uint63, 58%uint63); (15%uint63, 51%uint63); (54%uint63, 59%uint63); (14%uint63, 53%uint63); (46%uint63, 57%uint63); (15%uint63, 55%uint63); (14%uint63, 53%uint63); (16%uint63, 6%uint63); (63%uint63, 56%uint63); (15%uint63, 55%uint63); (54%uint63, 38%uint63); (16%uint63, 6%uint63); (61%uint63, 50%uint63); (48%uint63, 25%uint63); (14%uint63, 32%uint63); (40%uint63, 44%uint63); (63%uint63, 56%uint63); (46%uint63, 26%uint63); (63%uint63, 56%uint63); (46%uint63, 57%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (26%uint63, 21%uint63); (41%uint63, 23%uint63); (41%uint63, 28%uint63); (41%uint63, 30%uint63); (41%uint63, 32%uint63); (41%uint63, 38%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (41%uint63, 55%uint63); (37%uint63, 22%uint63); (59%uint63, 24%uint63); (46%uint63, 25%uint63); (14%uint63, 29%uint63); (59%uint63, 27%uint63); (52%uint63, 42%uint63); (14%uint63, 34%uint63); (53%uint63, 31%uint63); (15%uint63, 43%uint63); (61%uint63, 35%uint63); (59%uint63, 33%uint63); (61%uint63, 39%uint63); (14%uint63, 44%uint63); (15%uint63, 48%uint63); (59%uint63, 36%uint63); (14%uint63, 47%uint63); (41%uint63, 54%uint63); (61%uint63, 45%uint63); (59%uint63, 40%uint63); (14%uint63, 50%uint63); (52%uint63, 56%uint63); (37%uint63, 51%uint63); (16%uint63, 62%uint63); (15%uint63, 57%uint63); (59%uint63, 49%uint63); (41%uint63, 54%uint63); (15%uint63, 57%uint63); (16%uint63, 62%uint63); (14%uint63, 60%uint63); (15%uint63, 57%uint63); (59%uint63, 24%uint63); (52%uint63, 42%uint63); (41%uint63, 54%uint63); (46%uint63, 25%uint63); (61%uint63, 58%uint63); (37%uint63, 51%uint63); (16%uint63, 62%uint63); (59%uint63, 63%uint63); (41%uint63, 28%uint63); (15%uint63, 57%uint63); (41%uint63, 54%uint63); (17%uint63, 7%uint63); (14%uint63, 60%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (7%uint63, 4%uint63); (3%uint63, 10%uint63); (9%uint63, 6%uint63); (5%uint63, 23%uint63); (18%uint63, 11%uint63); (8%uint63, 36%uint63); (7%uint63, 14%uint63); (41%uint63, 19%uint63); (7%uint63, 15%uint63); (12%uint63, 21%uint63); (13%uint63, 44%uint63); (26%uint63, 22%uint63); (47%uint63, 20%uint63); (16%uint63, 23%uint63); (17%uint63, 23%uint63); (49%uint63, 32%uint63); (54%uint63, 35%uint63); (7%uint63, 34%uint63); (28%uint63, 44%uint63); (33%uint63, 44%uint63); (24%uint63, 42%uint63); (46%uint63, 36%uint63); (25%uint63, 21%uint63); (43%uint63, 56%uint63); (26%uint63, 52%uint63); (7%uint63, 31%uint63); (54%uint63, 57%uint63); (47%uint63, 20%uint63); (47%uint63, 37%uint63); (47%uint63, 38%uint63); (40%uint63, 23%uint63); (29%uint63, 44%uint63); (47%uint63, 20%uint63); (27%uint63, 23%uint63); (30%uint63, 44%uint63); (39%uint63, 21%uint63); (50%uint63, 44%uint63); (51%uint63, 44%uint63); (26%uint63, 52%uint63); (54%uint63, 35%uint63); (7%uint63, 59%uint63); (58%uint63, 42%uint63); (7%uint63, 55%uint63); (45%uint63, 21%uint63); (26%uint63, 52%uint63); (41%uint63, 19%uint63); (7%uint63, 59%uint63); (47%uint63, 60%uint63); (7%uint63, 34%uint63); (47%uint63, 20%uint63); (47%uint63, 20%uint63); (46%uint63, 36%uint63); (54%uint63, 57%uint63); (7%uint63, 34%uint63); (63%uint63, 23%uint63); (46%uint63, 36%uint63); (48%uint63, 44%uint63); (43%uint63, 56%uint63); (53%uint63, 23%uint63); (51%uint63, 44%uint63); (43%uint63, 56%uint63); (54%uint63, 57%uint63); (54%uint63, 35%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_036_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_0RG1RA_1LC1RE_---1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_0LG1LA_1RC1LE_---1RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_0RG1RA_1LE0RE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_0LG1LA_1RE0LE_---1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LC0RE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RC0LE_---0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LC0RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RC0LE_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LC0RE_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RC0LE_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LC0RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RC0LE_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LE0RE_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RE0LE_---1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_1RG1RA_1LE0RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_1LG1LA_1RE0LE_---1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_0LF---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_1LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_1RD---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_1LF---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0LD_1LE0RF_1LF0LB_1RA1RD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RE0RD_1RE0LF_1RF0RB_1LA1LD_0LE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RE0LD_1LB1LC_1RF1LE_---1RA_1LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LE0RD_1RB1RC_1LF1RE_---1LA_1RC0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_15 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RE0LD_1LB1LC_1RF1LE_---1RA_1LE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LE0RD_1RB1RC_1LF1RE_---1LA_1RE0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_16 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RF0LD_0RE1LG_0RF0LB_---1RA_0LA1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_1LF0RD_0LE1RG_0LF0RB_---1LA_0RA1RE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_17 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RF0LD_1LE1LC_1RE0RB_1RA1RC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LG_1LF0RD_1RE1RC_1LE0LB_1LA1LC_1LF---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_18 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LD0LB_1RE0LA_0RF1RG_---1RD_0RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RB_0RD0RB_1LE0RA_0LF1LG_---1LD_0LA0RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_19 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LD0LB_1RE0LA_0RF1RG_---1RD_0RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RB_0RD0RB_1LE0RA_0LF1LG_---1LD_0LA1LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_20 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RD1LD_1LE0RA_0RF0LG_---1RE_1LE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RB_1LD1RD_1RE0LA_0LF0RG_---1LE_1RE1RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_21 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LB_0LC0RE_1RF0RG_0RA1RE_1LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RD_1LD0RB_0RC0LE_1LF0LG_0LA1LE_1RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_22 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LB_0LC0RE_1RF1RG_0RA1RE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RD_1LD0RB_0RC0LE_1LF1LG_0LA1LE_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_23 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RE1RA_1LE0LD_0LB0RF_1RG1RA_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RD_1LE1LA_1RE0RD_0RB0LF_1LG1LA_---0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_24 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RB0RE_1LC0RF_1RG1RD_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LB0LE_1RC0LF_1LG1LD_---0LC") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_25 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RC1RF_1LA0LC_0LA1RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LC1LF_1RA0RC_0RA1LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_26 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0LG0RF_0RC0RA_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LE---_0RG0LF_0LC0LA_0RA0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_27 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE0RG_0LF0LA_1RG0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LE0LG_0RF0RA_1LG0LG_1LC---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_28 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RD1LB_1RE0LB_1RF0LA_1RG0RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LD1RB_1LE0RB_1LF0RA_1LG0LD_0RD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_29 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RE0LD_0RE0LD_0LF0RG_1LB0RF_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LE0RD_0LE0RD_0RF0LG_1RB0LF_---0LA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_30 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD1LB_1RA1LE_1RF0RB_---1RE_0LB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD1RB_1LA1RE_1LF0LB_---1LE_0RB0RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_31 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_0LA1RE_0RF---_1RG1LA_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_0RA1LE_0LF---_1LG1RA_0LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_32 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_0LC1RE_0RF---_1RG1LA_0RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_0RC1LE_0LF---_1LG1RA_0LA1LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_33 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_0RA1RE_0RF---_1RG1LA_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_0LA1LE_0LF---_1LG1RA_0LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_34 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_1LB1RE_0RF---_1RG1LA_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_1RB1LE_0LF---_1LG1RA_0LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_35 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_1LC1RE_0RF---_1RG1LA_0RC1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_1RC1LE_0LF---_1LG1RA_0LC1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_36 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA1RD_0LE1RE_0LC0LF_1LE0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA1LD_0RE1LE_0RC0RF_1RE0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_37 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0LD_1LE0RG_0LF0LC_0RA0RE_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE0RD_1RE0LG_0RF0RC_0LA0LE_1LF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_38 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LE1LB_1LA0RF_0RG1RA_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RE1RB_1RA0LF_0LG1LA_---1LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_39 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LA0LD_0RE1RG_1LB0LD_---1RA_0LE0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RA0RD_0LE1LG_1RB0RD_---1LA_0RE0LG") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_40 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0RA_0LE0LC_1LA0LE_0RG---_0RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0LA_0RE0RC_1RA0RE_0LG---_0LC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_41 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LB_1RA1LE_1RA0LA_0RG0LE_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RB_1LA1RE_1LA0RA_0LG0RE_---1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_42 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1RE0LG_---1LB_0LE0LG_1RG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA0RB_1LE0RG_---1RB_0RE0RG_1LG0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_43 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC1LB_0RG0LB_0RA0LG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LE0RD_1RC1RB_0LG0RB_0LA0RG_---0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_44 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC1LB_0RG0RA_0LA0LG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LE0RD_1RC1RB_0LG0LA_0RA0RG_---0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_45 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC1LB_0RG0RA_0RA0LG_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LE0RD_1RC1RB_0LG0LA_0LA0RG_---0LC") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_46 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_1RA---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_47 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_1RE---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_48 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1LE1RF_1RA1LD_1RE0RF_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1RE1LF_1LA1RD_1LE0LF_1RF---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_49 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RA1LC_1RA1RE_1RD0LF_1LA1LE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC1LG_0LA1RC_1LA1LE_1LD0RF_1RA1RE_0RE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_50 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1LD_1RE0RC_1LF0RA_0LG1LE_0LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC---_0LD1RD_1LE0LC_1RF0LA_0RG1RE_0RA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_51 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RD_1RF1LE_0LD0RC_1RG0LF_0RB0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LD_1LF1RE_0RD0LC_1LG0RF_0LB0RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_52 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1RA_1RE0RB_0LF1RG_1LA1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1LA_1LE0LB_0RF1LG_1RA1RF_---0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_53 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA0RC_0RE1RF_1LF0RA_0LG---_1LB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RD_0RA0LC_0LE1LF_1RF0LA_0RG---_1RB0RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_54 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1RG1LF_0LE0LG_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD1LA_1RB---_1LG1RF_0RE0RG_0LA0LE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_55 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA0LC_1RE---_1LB0RG_1LC1RF_0RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA0RC_1LE---_1RB0LG_1RC1LF_0LE0LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_56 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA1RA_0RG1RE_1LB0RB_0LE1LA_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA1LA_0LG1LE_1RB0LB_0RE1RA_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_57 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_0LE0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_0RE0RD_1LF0RB_0LA0LG_1LE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_58 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RA_0LE0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LA_0RE0RD_1LF0RB_0LA0LG_1LE---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_59 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_1RE---_1LF1RA_0LA0LG_1LC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA0RF_1LE---_1RF1LA_0RA0RG_1RC0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_60 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LD0RG_0LF1RE_0RF---_1LG0LD_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RD0LG_0RF1LE_0LF---_1RG0RD_0RA0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_61 : ~halts (TM_from_str "1RB0RD_1RC0RA_0RD0RG_1LE0LG_0LF0LB_1RA1LE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_0LD0LG_1RE0RG_0RF0RB_1LA1RE_0RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_62 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LF_0LF0RE_---0RC_1LG1RA_0LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0RF_0RF0LE_---0LC_1RG1LA_0RA0RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_63 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0RF_0LE0LG_1LF0RE_0LA0LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD0LF_0RE0RG_1RF0LE_0RA0RB_---0RE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_64 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0RF_0LE0LG_1LF0RE_0LA0LB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD0LF_0RE0RG_1RF0LE_0RA0RB_---1RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_65 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD1RB_0LE0LG_1LF0RE_0LA0LB_---0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD1LB_0RE0RG_1RF0LE_0RA0RB_---0RE") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_66 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD1RB_0LE0LG_1LF0RE_0LA0LB_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD1LB_0RE0RG_1RF0LE_0RA0RB_---1RB") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_67 : ~halts (TM_from_str "1RB0RD_1RC0RB_0RD0RG_1LE0LE_0LF---_1LA0LC_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LB_0LD0LG_1RE0RE_0RF---_1RA0RC_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_68 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0LC_1LF1LE_1LD0RG_0LA1LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA0RC_1RF1RE_1RD0LG_0RA1RC_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_69 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0RG_---0RE_1LE0LF_1LC0LE_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA0LG_---0LE_1RE0RF_1RC0RE_1LA0RG") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_70 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0RA_1LE0LF_1LA0LD_0LC0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0LA_1RE0RF_1RA0RD_0RC0LG_0LF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_71 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LD0RE_1RE1LD_0RA0LF_---1LG_0LC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LD_0RD0LE_1LE1RD_0LA0RF_---1RG_0RC0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_72 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LF_1RA1LE_0LD0RF_---1LG_0LA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RF_1LA1RE_0RD0LF_---1RG_0RA0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_73 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LF_1RA1LE_0LD0RF_---1LG_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RF_1LA1RE_0RD0LF_---1RG_0RA0LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_74 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LG_1RA1LE_0LD0RF_---1LG_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RG_1LA1RE_0RD0LF_---1RG_0RA1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_036_75 : ~halts (TM_from_str "1RB0RD_1RC0RF_0RD---_1RE0LF_0LB0RF_1LG1RA_1LE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_0LD---_1LE0RF_0RB0LF_1RG1LA_1RE0RE") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_76 : ~halts (TM_from_str "1RB0RD_1RC0RF_0RD0RG_1LE0LG_0LF0LB_1RB1LE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_0LD0LG_1RE0RG_0RF0RB_1LB1RE_0RA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_77 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LF_1RA1LE_0LD0LA_0LD0LG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RF_1LA1RE_0RD0RA_0RD0RG_---1LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_78 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LF_1RA1LE_0LD0LA_0LD0RG_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RF_1LA1RE_0RD0RA_0RD0LG_0RC---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_79 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LF_1RA1LE_0LD0LA_0LD1LG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RF_1LA1RE_0RD0RA_0RD1RG_---0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_80 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LF_1RA1LE_0LD0LA_0LD1LG_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RF_1LA1RE_0RD0RA_0RD1RG_---0LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_81 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LF_1RA1LE_1RF0LA_0LD1LG_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RF_1LA1RE_1LF0RA_0RD1RG_---0RD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_82 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LG_1RA1LE_0LD0LA_0LD---_---1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RG_1LA1RE_0RD0RA_0RD---_---1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_83 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LG_1RA1LE_0LD0LA_0LD---_0LC0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RG_1LA1RE_0RD0RA_0RD---_0RC0LG") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_84 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LG_1RA1LE_0LD0LA_0LD0RG_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RG_1LA1RE_0RD0RA_0RD0LG_---1RF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_85 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LG_1RA1LE_0LD0LA_0LG---_0RE1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RG_1LA1RE_0RD0RA_0RG---_0LE1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_86 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LG_1RA1LE_0LD0LA_0LG---_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RG_1LA1RE_0RD0RA_0RG---_1LA1RA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_87 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1LF_1RA1LE_0LD0LA_0LD0RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1RF_1LA1RE_0RD0RA_0RD0LG_---0RC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_88 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1LF_1RA1LE_0RC0LA_0LD0RG_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1RF_1LA1RE_0LC0RA_0RD0LG_---0RC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_89 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LE_1RE1LC_1LC0RA_1RG1LB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RE_1LE1RC_1RC0LA_1LG1RB_---0RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_90 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LE_1RE1LC_1LC0RA_1RG1RB_---0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RE_1LE1RC_1RC0LA_1LG1LB_---0RA") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_91 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0LC_1RE0RE_1RF1RA_1LC1LF_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA0RC_1LE0LE_1LF1LA_1RC1RF_---0LC") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_92 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0LF_1RA1LE_0RF0LA_---1LG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RA0RF_1LA1RE_0LF0RA_---1RG_0RD0LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_93 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0LF_1RA1LE_1RF0LA_---1LG_0LD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RA0RF_1LA1RE_1LF0RA_---1RG_0RD0LF") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_94 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0LF_1LA1RE_---1LC_1LB1LC_0RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0RF_1RA1LE_---1RC_1RB1RC_0LB1LA") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_95 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RA_0LB0LE_0RF0LC_1LG---_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LA_0RB0RE_0LF0RC_1RG---_0RA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_96 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RD_1RA0LE_1LF0LF_0LD0LC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LD_1LA0RE_1RF0RF_0RD0RC_1LF---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_036_97 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RE_0LF0LC_1RF0LD_1RA1LE_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LE_0RF0RC_1LF0RD_1LA1RE_0LE---") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_036_98 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RG_1RE---_1LF0RA_0LG1LC_0RB0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1RB_0RA0LG_1LE---_1RF0LA_0RG1RC_0LB0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_036_99 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LA0RA_1RE1RG_1LF0LB_0LC0LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1LC1RC_0RA0LA_1LE1LG_1RF0RB_0RC0RE_1LA---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
