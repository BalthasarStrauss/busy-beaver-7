(* FAR7_035.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 35/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (6%uint63, 3%uint63); (4%uint63, 11%uint63); (7%uint63, 17%uint63); (12%uint63, 14%uint63); (9%uint63, 20%uint63); (19%uint63, 5%uint63); (26%uint63, 22%uint63); (10%uint63, 45%uint63); (37%uint63, 31%uint63); (40%uint63, 38%uint63); (13%uint63, 33%uint63); (25%uint63, 8%uint63); (21%uint63, 47%uint63); (7%uint63, 17%uint63); (16%uint63, 45%uint63); (59%uint63, 38%uint63); (27%uint63, 33%uint63); (9%uint63, 57%uint63); (19%uint63, 18%uint63); (35%uint63, 33%uint63); (63%uint63, 15%uint63); (7%uint63, 17%uint63); (36%uint63, 45%uint63); (9%uint63, 57%uint63); (19%uint63, 24%uint63); (52%uint63, 23%uint63); (50%uint63, 47%uint63); (54%uint63, 47%uint63); (46%uint63, 45%uint63); (48%uint63, 45%uint63); (7%uint63, 17%uint63); (44%uint63, 45%uint63); (28%uint63, 55%uint63); (59%uint63, 38%uint63); (60%uint63, 47%uint63); (40%uint63, 38%uint63); (52%uint63, 29%uint63); (7%uint63, 17%uint63); (34%uint63, 45%uint63); (52%uint63, 30%uint63); (54%uint63, 47%uint63); (62%uint63, 45%uint63); (60%uint63, 47%uint63); (59%uint63, 38%uint63); (43%uint63, 33%uint63); (40%uint63, 38%uint63); (7%uint63, 17%uint63); (40%uint63, 38%uint63); (9%uint63, 57%uint63); (63%uint63, 32%uint63); (44%uint63, 45%uint63); (19%uint63, 49%uint63); (59%uint63, 38%uint63); (63%uint63, 39%uint63); (41%uint63, 55%uint63); (44%uint63, 45%uint63); (35%uint63, 33%uint63); (9%uint63, 57%uint63); (52%uint63, 42%uint63); (63%uint63, 51%uint63); (53%uint63, 45%uint63); (40%uint63, 38%uint63); (19%uint63, 58%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 11%uint63); (7%uint63, 15%uint63); (8%uint63, 14%uint63); (16%uint63, 6%uint63); (9%uint63, 19%uint63); (23%uint63, 24%uint63); (20%uint63, 10%uint63); (30%uint63, 27%uint63); (12%uint63, 47%uint63); (13%uint63, 45%uint63); (34%uint63, 33%uint63); (17%uint63, 49%uint63); (62%uint63, 15%uint63); (28%uint63, 45%uint63); (16%uint63, 21%uint63); (52%uint63, 22%uint63); (58%uint63, 59%uint63); (38%uint63, 45%uint63); (16%uint63, 25%uint63); (9%uint63, 36%uint63); (18%uint63, 47%uint63); (41%uint63, 26%uint63); (62%uint63, 15%uint63); (9%uint63, 50%uint63); (39%uint63, 47%uint63); (62%uint63, 15%uint63); (35%uint63, 49%uint63); (44%uint63, 49%uint63); (41%uint63, 31%uint63); (54%uint63, 47%uint63); (55%uint63, 47%uint63); (62%uint63, 15%uint63); (41%uint63, 32%uint63); (52%uint63, 37%uint63); (38%uint63, 45%uint63); (40%uint63, 47%uint63); (51%uint63, 49%uint63); (34%uint63, 33%uint63); (58%uint63, 59%uint63); (16%uint63, 46%uint63); (55%uint63, 47%uint63); (58%uint63, 59%uint63); (52%uint63, 56%uint63); (29%uint63, 45%uint63); (9%uint63, 50%uint63); (53%uint63, 45%uint63); (44%uint63, 49%uint63); (62%uint63, 15%uint63); (38%uint63, 45%uint63); (52%uint63, 57%uint63); (16%uint63, 61%uint63); (60%uint63, 49%uint63); (34%uint63, 33%uint63); (34%uint63, 33%uint63); (43%uint63, 47%uint63); (40%uint63, 47%uint63); (41%uint63, 42%uint63); (62%uint63, 15%uint63); (52%uint63, 63%uint63); (9%uint63, 50%uint63); (23%uint63, 24%uint63); (40%uint63, 47%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (4%uint63, 5%uint63); (3%uint63, 7%uint63); (6%uint63, 42%uint63); (4%uint63, 8%uint63); (10%uint63, 11%uint63); (4%uint63, 9%uint63); (14%uint63, 32%uint63); (18%uint63, 12%uint63); (19%uint63, 13%uint63); (15%uint63, 44%uint63); (23%uint63, 52%uint63); (25%uint63, 54%uint63); (26%uint63, 55%uint63); (16%uint63, 42%uint63); (4%uint63, 17%uint63); (4%uint63, 20%uint63); (27%uint63, 21%uint63); (30%uint63, 44%uint63); (31%uint63, 44%uint63); (19%uint63, 43%uint63); (56%uint63, 57%uint63); (36%uint63, 44%uint63); (33%uint63, 42%uint63); (40%uint63, 44%uint63); (34%uint63, 42%uint63); (35%uint63, 42%uint63); (61%uint63, 44%uint63); (45%uint63, 44%uint63); (47%uint63, 44%uint63); (4%uint63, 17%uint63); (4%uint63, 17%uint63); (50%uint63, 32%uint63); (4%uint63, 58%uint63); (4%uint63, 59%uint63); (4%uint63, 60%uint63); (4%uint63, 37%uint63); (27%uint63, 46%uint63); (27%uint63, 48%uint63); (27%uint63, 49%uint63); (4%uint63, 38%uint63); (27%uint63, 53%uint63); (22%uint63, 11%uint63); (26%uint63, 55%uint63); (24%uint63, 11%uint63); (4%uint63, 39%uint63); (56%uint63, 57%uint63); (4%uint63, 41%uint63); (56%uint63, 57%uint63); (56%uint63, 57%uint63); (51%uint63, 42%uint63); (4%uint63, 20%uint63); (50%uint63, 32%uint63); (56%uint63, 57%uint63); (50%uint63, 32%uint63); (50%uint63, 32%uint63); (35%uint63, 42%uint63); (50%uint63, 32%uint63); (19%uint63, 43%uint63); (19%uint63, 43%uint63); (19%uint63, 43%uint63); (4%uint63, 17%uint63); (47%uint63, 44%uint63); (47%uint63, 44%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 5%uint63); (11%uint63, 7%uint63); (12%uint63, 8%uint63); (41%uint63, 2%uint63); (16%uint63, 29%uint63); (50%uint63, 3%uint63); (24%uint63, 37%uint63); (25%uint63, 38%uint63); (22%uint63, 14%uint63); (23%uint63, 17%uint63); (50%uint63, 9%uint63); (50%uint63, 10%uint63); (35%uint63, 19%uint63); (25%uint63, 38%uint63); (42%uint63, 39%uint63); (50%uint63, 13%uint63); (25%uint63, 38%uint63); (45%uint63, 26%uint63); (44%uint63, 61%uint63); (48%uint63, 27%uint63); (47%uint63, 40%uint63); (50%uint63, 15%uint63); (50%uint63, 21%uint63); (50%uint63, 18%uint63); (50%uint63, 20%uint63); (44%uint63, 61%uint63); (44%uint63, 61%uint63); (56%uint63, 36%uint63); (16%uint63, 29%uint63); (63%uint63, 57%uint63); (63%uint63, 60%uint63); (47%uint63, 40%uint63); (47%uint63, 40%uint63); (48%uint63, 62%uint63); (50%uint63, 28%uint63); (25%uint63, 38%uint63); (16%uint63, 29%uint63); (16%uint63, 29%uint63); (25%uint63, 38%uint63); (25%uint63, 38%uint63); (41%uint63, 2%uint63); (50%uint63, 32%uint63); (63%uint63, 60%uint63); (50%uint63, 34%uint63); (50%uint63, 30%uint63); (48%uint63, 53%uint63); (50%uint63, 33%uint63); (50%uint63, 31%uint63); (48%uint63, 55%uint63); (41%uint63, 2%uint63); (48%uint63, 62%uint63); (47%uint63, 40%uint63); (44%uint63, 61%uint63); (48%uint63, 62%uint63); (44%uint63, 61%uint63); (50%uint63, 52%uint63); (25%uint63, 38%uint63); (47%uint63, 40%uint63); (47%uint63, 40%uint63); (25%uint63, 38%uint63); (16%uint63, 29%uint63); (44%uint63, 61%uint63); (50%uint63, 58%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 30%uint63); (13%uint63, 3%uint63); (14%uint63, 31%uint63); (16%uint63, 47%uint63); (15%uint63, 32%uint63); (17%uint63, 34%uint63); (20%uint63, 38%uint63); (21%uint63, 39%uint63); (23%uint63, 42%uint63); (26%uint63, 43%uint63); (27%uint63, 44%uint63); (27%uint63, 44%uint63); (13%uint63, 5%uint63); (18%uint63, 47%uint63); (19%uint63, 47%uint63); (13%uint63, 6%uint63); (22%uint63, 47%uint63); (13%uint63, 7%uint63); (13%uint63, 8%uint63); (24%uint63, 47%uint63); (25%uint63, 47%uint63); (13%uint63, 9%uint63); (28%uint63, 47%uint63); (13%uint63, 10%uint63); (13%uint63, 11%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (13%uint63, 12%uint63); (13%uint63, 12%uint63); (33%uint63, 30%uint63); (35%uint63, 30%uint63); (36%uint63, 30%uint63); (63%uint63, 48%uint63); (37%uint63, 30%uint63); (63%uint63, 49%uint63); (63%uint63, 50%uint63); (63%uint63, 51%uint63); (40%uint63, 30%uint63); (41%uint63, 30%uint63); (63%uint63, 52%uint63); (63%uint63, 53%uint63); (45%uint63, 30%uint63); (46%uint63, 30%uint63); (46%uint63, 30%uint63); (63%uint63, 54%uint63); (63%uint63, 54%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (14%uint63, 31%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (17%uint63, 34%uint63); (21%uint63, 39%uint63); (21%uint63, 39%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (13%uint63, 55%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (21%uint63, 3%uint63); (4%uint63, 30%uint63); (13%uint63, 32%uint63); (22%uint63, 47%uint63); (14%uint63, 33%uint63); (15%uint63, 36%uint63); (16%uint63, 38%uint63); (17%uint63, 39%uint63); (18%uint63, 42%uint63); (19%uint63, 44%uint63); (20%uint63, 45%uint63); (20%uint63, 45%uint63); (23%uint63, 47%uint63); (24%uint63, 47%uint63); (25%uint63, 47%uint63); (26%uint63, 47%uint63); (27%uint63, 47%uint63); (28%uint63, 47%uint63); (29%uint63, 47%uint63); (29%uint63, 47%uint63); (21%uint63, 5%uint63); (21%uint63, 6%uint63); (21%uint63, 7%uint63); (21%uint63, 8%uint63); (21%uint63, 9%uint63); (21%uint63, 10%uint63); (21%uint63, 11%uint63); (21%uint63, 12%uint63); (21%uint63, 12%uint63); (31%uint63, 30%uint63); (63%uint63, 48%uint63); (34%uint63, 30%uint63); (35%uint63, 30%uint63); (63%uint63, 49%uint63); (63%uint63, 50%uint63); (37%uint63, 30%uint63); (63%uint63, 51%uint63); (40%uint63, 30%uint63); (41%uint63, 30%uint63); (63%uint63, 52%uint63); (63%uint63, 53%uint63); (43%uint63, 30%uint63); (63%uint63, 54%uint63); (46%uint63, 30%uint63); (46%uint63, 30%uint63); (63%uint63, 54%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (15%uint63, 36%uint63); (15%uint63, 36%uint63); (15%uint63, 36%uint63); (15%uint63, 36%uint63); (17%uint63, 39%uint63); (17%uint63, 39%uint63); (15%uint63, 36%uint63); (15%uint63, 36%uint63); (21%uint63, 55%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (24%uint63, 4%uint63); (3%uint63, 47%uint63); (25%uint63, 8%uint63); (5%uint63, 49%uint63); (26%uint63, 9%uint63); (27%uint63, 12%uint63); (28%uint63, 13%uint63); (6%uint63, 51%uint63); (7%uint63, 53%uint63); (29%uint63, 14%uint63); (32%uint63, 15%uint63); (10%uint63, 55%uint63); (11%uint63, 57%uint63); (16%uint63, 60%uint63); (17%uint63, 62%uint63); (37%uint63, 18%uint63); (39%uint63, 19%uint63); (20%uint63, 63%uint63); (20%uint63, 63%uint63); (39%uint63, 19%uint63); (32%uint63, 15%uint63); (32%uint63, 15%uint63); (32%uint63, 15%uint63); (24%uint63, 30%uint63); (24%uint63, 36%uint63); (24%uint63, 38%uint63); (24%uint63, 40%uint63); (24%uint63, 42%uint63); (24%uint63, 44%uint63); (5%uint63, 49%uint63); (28%uint63, 13%uint63); (24%uint63, 45%uint63); (28%uint63, 13%uint63); (28%uint63, 13%uint63); (28%uint63, 13%uint63); (5%uint63, 49%uint63); (24%uint63, 46%uint63); (5%uint63, 49%uint63); (24%uint63, 46%uint63); (5%uint63, 49%uint63); (28%uint63, 13%uint63); (5%uint63, 49%uint63); (39%uint63, 19%uint63); (5%uint63, 49%uint63); (5%uint63, 49%uint63); (5%uint63, 49%uint63); (48%uint63, 47%uint63); (25%uint63, 8%uint63); (50%uint63, 47%uint63); (25%uint63, 8%uint63); (52%uint63, 47%uint63); (25%uint63, 8%uint63); (54%uint63, 47%uint63); (25%uint63, 8%uint63); (56%uint63, 47%uint63); (25%uint63, 8%uint63); (58%uint63, 47%uint63); (25%uint63, 8%uint63); (25%uint63, 8%uint63); (59%uint63, 47%uint63); (25%uint63, 8%uint63); (61%uint63, 47%uint63); (61%uint63, 47%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 4%uint63); (38%uint63, 5%uint63); (39%uint63, 7%uint63); (6%uint63, 25%uint63); (40%uint63, 17%uint63); (43%uint63, 8%uint63); (41%uint63, 23%uint63); (42%uint63, 24%uint63); (49%uint63, 12%uint63); (50%uint63, 14%uint63); (51%uint63, 15%uint63); (44%uint63, 29%uint63); (52%uint63, 16%uint63); (45%uint63, 30%uint63); (46%uint63, 31%uint63); (47%uint63, 32%uint63); (55%uint63, 26%uint63); (48%uint63, 33%uint63); (53%uint63, 18%uint63); (48%uint63, 33%uint63); (54%uint63, 20%uint63); (54%uint63, 20%uint63); (56%uint63, 27%uint63); (57%uint63, 28%uint63); (9%uint63, 25%uint63); (10%uint63, 25%uint63); (11%uint63, 25%uint63); (13%uint63, 25%uint63); (57%uint63, 34%uint63); (57%uint63, 35%uint63); (57%uint63, 36%uint63); (57%uint63, 37%uint63); (57%uint63, 37%uint63); (19%uint63, 25%uint63); (21%uint63, 25%uint63); (22%uint63, 25%uint63); (22%uint63, 25%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (39%uint63, 62%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (38%uint63, 5%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (39%uint63, 63%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (38%uint63, 5%uint63); (43%uint63, 61%uint63); (43%uint63, 61%uint63); (43%uint63, 61%uint63); (57%uint63, 28%uint63); (57%uint63, 28%uint63); (57%uint63, 28%uint63); (42%uint63, 58%uint63); (41%uint63, 23%uint63); (41%uint63, 23%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (56%uint63, 24%uint63); (16%uint63, 55%uint63); (18%uint63, 46%uint63); (14%uint63, 48%uint63); (12%uint63, 54%uint63); (16%uint63, 57%uint63); (16%uint63, 58%uint63); (16%uint63, 59%uint63); (16%uint63, 59%uint63); (12%uint63, 60%uint63); (12%uint63, 61%uint63); (12%uint63, 62%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (12%uint63, 63%uint63); (18%uint63, 47%uint63); (12%uint63, 63%uint63); (18%uint63, 47%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (14%uint63, 51%uint63); (14%uint63, 52%uint63); (14%uint63, 53%uint63); (14%uint63, 53%uint63); (20%uint63, 10%uint63); (19%uint63, 45%uint63); (19%uint63, 45%uint63); (15%uint63, 21%uint63); (15%uint63, 25%uint63); (15%uint63, 26%uint63); (15%uint63, 27%uint63); (15%uint63, 28%uint63); (15%uint63, 28%uint63); (13%uint63, 23%uint63); (17%uint63, 22%uint63); (56%uint63, 29%uint63); (17%uint63, 36%uint63); (17%uint63, 38%uint63); (17%uint63, 38%uint63); (13%uint63, 39%uint63); (13%uint63, 40%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (9%uint63, 4%uint63); (3%uint63, 10%uint63); (15%uint63, 5%uint63); (6%uint63, 14%uint63); (8%uint63, 22%uint63); (15%uint63, 18%uint63); (23%uint63, 11%uint63); (15%uint63, 20%uint63); (34%uint63, 28%uint63); (7%uint63, 10%uint63); (13%uint63, 58%uint63); (25%uint63, 16%uint63); (15%uint63, 21%uint63); (12%uint63, 10%uint63); (37%uint63, 35%uint63); (17%uint63, 58%uint63); (15%uint63, 24%uint63); (8%uint63, 31%uint63); (29%uint63, 26%uint63); (8%uint63, 36%uint63); (8%uint63, 40%uint63); (19%uint63, 10%uint63); (39%uint63, 35%uint63); (8%uint63, 42%uint63); (41%uint63, 35%uint63); (27%uint63, 58%uint63); (15%uint63, 30%uint63); (6%uint63, 52%uint63); (63%uint63, 35%uint63); (8%uint63, 42%uint63); (32%uint63, 10%uint63); (44%uint63, 60%uint63); (47%uint63, 60%uint63); (34%uint63, 28%uint63); (6%uint63, 52%uint63); (33%uint63, 10%uint63); (34%uint63, 28%uint63); (48%uint63, 60%uint63); (34%uint63, 28%uint63); (38%uint63, 10%uint63); (34%uint63, 28%uint63); (46%uint63, 10%uint63); (25%uint63, 54%uint63); (63%uint63, 35%uint63); (29%uint63, 49%uint63); (61%uint63, 60%uint63); (63%uint63, 35%uint63); (63%uint63, 35%uint63); (27%uint63, 58%uint63); (29%uint63, 49%uint63); (15%uint63, 55%uint63); (43%uint63, 10%uint63); (15%uint63, 24%uint63); (53%uint63, 58%uint63); (8%uint63, 42%uint63); (15%uint63, 62%uint63); (13%uint63, 58%uint63); (45%uint63, 10%uint63); (23%uint63, 57%uint63); (51%uint63, 58%uint63); (63%uint63, 35%uint63); (8%uint63, 42%uint63); (34%uint63, 28%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_035_00 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1LA_1LC0LE_1LA1RF_1RE1RG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD1RA_1RC0RE_1RA1LF_1LE1LG_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_01 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LC0LA_1LE0RA_1LF0LD_1RG0LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RC0RA_1RE0LA_1RF0RD_1LG0RD_---0LB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_02 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RE_1LE1LD_0RF0LD_---1RA_0RC1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LE_1RE1RD_0LF0RD_---1LA_0LC1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_03 : ~halts (TM_from_str "1RB0RD_0RC1LB_1LD0RE_1RB---_1RA0LF_0LG0LE_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC1RB_1RD0LE_1LB---_1LA0RF_0RG0RE_1RE0RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_04 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD0LD_1LA1LE_0LD0LF_1RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD0RD_1RA1RE_0RD0RF_1LB0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_05 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD0RG_1LE1LF_1RF0LD_0LE0RA_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD0LG_1RE1RF_1LF0RD_0RE0LA_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_06 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RD_0LE0LG_1LA0RA_0RB---_1LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LD_0RE0RG_1RA0LA_0LB---_1RD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_07 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD0LD_1LA1LE_0LD0LF_1RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_0LC1LF_1LD0RD_1RA1RE_0RD0RF_1LB0LG_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_08 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0RF_0RG1LE_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0LF_0LG1RE_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_09 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0RF_1RG1LC_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0LF_1LG1RC_---0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_10 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0RF_1RG1LC_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0LF_1LG1RC_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_11 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_1RC0RC_1LD0LF_0RB0LG_0LE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_1LC0LC_1RD0RF_0LB0RG_0RE0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_12 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LC_1RF0LE_1LD1LG_1RG1RG_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RC_1LF0RE_1RD1RG_1LG1LG_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_13 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD0LB_1RE1RG_0RF1RA_1RB0LC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RA_0RD0RB_1LE1LG_0LF1LA_1LB0RC_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RG1LD_1RE1LB_1RC0RF_---0RG_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LG1RD_1LE1RB_1LC0LF_---0LG_0RG1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_15 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LF0RD_---1RE_1RC0RG_1RE1LB_0RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RF0LD_---1LE_1LC0LG_1LE1RB_0LA0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_16 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LF0RD_---1RE_1RC0RG_1RE1LB_0RA1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RF0LD_---1LE_1LC0LG_1LE1RB_0LA1LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_17 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA1LD_1RE1LB_---0RF_0LF1RG_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA1RD_1LE1RB_---0LF_0RF1LG_0RG0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_18 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA1LD_1RE1LB_---0RF_0LG1RG_0LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA1RD_1LE1RB_---0LF_0RG1LG_0RG0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_19 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RF0RD_0RA1RE_0LB0LE_1LE0RG_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RC_1LF0LD_0LA1LE_0RB0RE_1RE0LG_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_20 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LD0LB_1RE0RG_0RA1RF_0LA0LF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RD_0RD0RB_1LE0LG_0LA1LF_0RA0RF_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_21 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LG0LD_1RE0RF_1RA1RE_0LB---_0LA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RD_0RG0RD_1LE0LF_1LA1LE_0RB---_0RA1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_22 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RG1LA_1RF0LE_1LD1LC_1RG0RB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RD_0LG1RA_1LF0RE_1RD1RC_1LG0LB_---0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_23 : ~halts (TM_from_str "1RB0RD_1LC0LD_1LA0LB_0RF1RE_0RA1RG_0LC1RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RD_1RA0RB_0LF1LE_0LA1LG_0RC1LD_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_24 : ~halts (TM_from_str "1RB0RD_1LC0LD_1LE1LA_1RE1LB_0RF1LB_---0RG_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RD_1RE1RA_1LE1RB_0LF1RB_---0LG_0LA1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_25 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LB_1RA0LC_0LE0RF_1RG---_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1RD0RB_1LA0RC_0RE0LF_1LG---_0LA0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_26 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC0RG_0LB1LF_1RD1RA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_0LC0LG_0RB1RF_1LD1LA_0LB---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_27 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1RF0RC_0RE0LG_---1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB0LF_1LF0LC_0LE0RG_---1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_035_28 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RC---_1RF0RC_1LG0RD_1LE0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LC---_1LF0LC_1RG0LD_1RE0RG") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_29 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RF0RC_0LA0LC_0RG0RC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA1RB_1LF0LC_0RA0RC_0LG0LC_---1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_30 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RF0RC_0LA0LC_0RG0RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA1RB_1LF0LC_0RA0RC_0LG0LE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_31 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RF0RC_0LA0LC_1RG0RC_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA1RB_1LF0LC_0RA0RC_1LG0LC_---0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_32 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RF0RC_0LA0LC_1RG0RC_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA1RB_1LF0LC_0RA0RC_1LG0LC_---0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_33 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RF0RC_0LA0LC_1RG0RE_---0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA1RB_1LF0LC_0RA0RC_1LG0LE_---0RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_34 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LD0LB_1RE1RG_0RA0RF_0LC0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_0RD0RB_1LE1LG_0LA0LF_0RC0LD_0LC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_35 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LD0LB_1RE1RG_0RA0RF_0LC1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_0RD0RB_1LE1LG_0LA0LF_0RC1RE_0LC---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_36 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD0LB_1RE0RB_1RA0RE_0LA0RG_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD0RB_1LE0LB_1LA0LE_0RA0LG_0LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_37 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD1LB_1RA0RE_1RG1RF_0LA0LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD1RB_1LA0LE_1LG1LF_0RA0RC_---1LC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_38 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_1RF1RC_0RG0LA_0LA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_1LE---_1LF1LC_0LG0RA_0RA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_39 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RF_0RC0LF_1LE0RG_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_1LE0LF_0LC0RF_1RE0LG_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_40 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_---1RE_1RD0RF_1LB0RG_1RB1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA1RB_---1LE_1LD0LF_1RB0LG_1LB1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_41 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RD0LB_1RA0RE_1RD0RG_1LB0LA_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RF_1LD0RB_1LA0LE_1LD0LG_1RB0RA_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_42 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RA0RD_1RF1LE_0LB---_1RA1RD_0RC0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0RG_0LA0LD_1LF1RE_0RB---_1LA1LD_0LC0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_035_43 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LD0LB_1RE0LF_0RF0RD_1LA0RG_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RD0RB_1LE0RF_0LF0LD_1RA0LG_1LD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_44 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LD0LB_1RE0RF_1RA1RE_0LG---_0LG0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RD0RB_1LE0LF_1LA1LE_0RG---_0RG0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_45 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0RA_1LE0RE_1RF1LC_---0RB_1LD1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0LA_1RE0LE_1LF1RC_---0LB_1RD1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_46 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LA1LC_0RF0LE_1LD1LG_---1RA_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RA1RC_0LF0RE_1RD1RG_---1LA_1RE0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_47 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_0RE0LF_---1LA_1LG1LC_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_0LE0RF_---1RA_1RG1RC_1RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_48 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1LE0LC_1RF0RB_---1RG_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1RE0RC_1LF0LB_---1LG_1LE0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_49 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1LE0LC_1RF1LE_---0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1RE0RC_1LF1RE_---0LG_1LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_50 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RA0RE_0LF0LG_0LE0RD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LA0LE_0RF0RG_0RE0LD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_51 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RA0RE_0LF1LG_0LE0RD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LA0LE_0RF1RG_0RE0LD_0RB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_52 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RA1LE_1RF0LC_---0RG_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LA1RE_1LF0RC_---0LG_0LE0RB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_53 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RE0LF_---0RA_1LG1LC_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LE0RF_---0LA_1RG1RC_1RA1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_54 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LB_---0RF_0RG0LA_1RC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RB_---0LF_0LG0RA_1LC1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_55 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LD_0RA0LE_1RC0RF_1RG0LB_---1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RD_0LA0RE_1LC0LF_1LG0RB_---1LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_56 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0LC0RG_0RB0RF_0LB0LC_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_0RC0LG_0LB0LF_0RB0RC_1RF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_57 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LD1RB_1RE0LC_1RF---_0RG0RF_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LB_0RD1LB_1LE0RC_1LF---_0LG0LF_1LA0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_58 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LD1RB_0RG0RE_1RF0LF_0LC---_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RD1LB_0LG0LE_1LF0RF_0RC---_1LC1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_59 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RE0LD_1LC1RG_1RF0RE_1RA0RA_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LB_1LE0RD_1RC1LG_1LF0LE_1LA0LA_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_60 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG0LD_0LE1RF_1RE1RA_0LG---_0RE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG0RD_0RE1LF_1LE1LA_0RG---_0LE0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_61 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RA0LD_1RE0LF_1LD0RG_1LC1LE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LA0RD_1LE0RF_1RD0LG_1RC1RE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_62 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RA0LD_1RE0LF_1LD1RG_1LC1LE_---0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LA0RD_1LE0RF_1RD1LG_1RC1RE_---0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_63 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_0LB0RF_1RA0RA_0LG0RG_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_0RB0LF_1LA0LA_0RG0LG_1RB---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_64 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1LB1RG_0LF0RF_---0RA_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1RB1LG_0RF0LF_---0LA_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_65 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1LB1RG_0RG0RF_---0RA_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1RB1LG_0LG0LF_---0LA_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_66 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1LB1RG_1LD0RF_---0RA_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1RB1LG_1RD0LF_---0LA_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_67 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1LB1RG_1LG0RF_---0RA_0LA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1RB1LG_1RG0LF_---0LA_0RA0LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_68 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RF0LD_1LE0RG_1RE0RB_1RA1RC_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LF0RD_1RE0LG_1LE0LB_1LA1LC_0RB---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_69 : ~halts (TM_from_str "1RB0RD_1LC0RD_1RF0LD_0LE0LB_1LB0RG_0RA0RE_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LD_1LF0RD_0RE0RB_1RB0LG_0LA0LE_1LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_70 : ~halts (TM_from_str "1RB0RD_1LC0RD_1RG0LD_1RA1LE_0RF1LE_---0LB_1RF0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LD_1LG0RD_1LA1RE_0LF1RE_---0RB_1LF0LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_71 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LC_0LE1RD_1RF0LB_1LG---_1RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RC_0RE1LD_1LF0RB_1RG---_1LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_72 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LC_0LE1RD_1RF0LB_1RG---_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RC_0RE1LD_1LF0RB_1LG---_1LA0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_73 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LC_0LE1RD_1RF0LB_1RG---_1RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RC_0RE1LD_1LF0RB_1LG---_1LA1LG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_74 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0LB_0RF0RG_0LB1LA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LA0RB_0LF0LG_0RB1RA_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_75 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0LB_1RF0RG_1LA0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LA0RB_1LF0LG_1RA0LE_0LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_76 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD1LC_1LA1LF_1RG1RF_0LD1LB_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD1RC_1RA1RF_1LG1LF_0RD1RB_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_77 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_1LC0RG_0LF1RF_1RA0LC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RE0RD_1RC0LG_0RF1LF_1LA0RC_0LF---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_78 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RA0LB_0RE1RG_0LF1RA_1LB1RC_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1LA0RB_0LE1LG_0RF1LA_1RB1LC_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_79 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RD0LB_0RG1RA_1LF0LE_1LB0LA_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1LD0RB_0LG1LA_1RF0RE_1RB0RA_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_035_80 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RE1LD_0LC0LE_0RF0RG_0LB0RF_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LE_1LE1RD_0RC0RE_0LF0LG_0RB0LF_1LA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_81 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LF0LD_1RE0LB_1LA0RG_1RA0LF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RF0RD_1LE0RB_1RA0LG_1LA0RF_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_035_82 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LE1LD_0LC0LB_1LA1LB_1RG0RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RE1RD_0RC0RB_1RA1RB_1LG0LA_---1LF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_83 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LB0LG_---1RF_1RA1RC_1LF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_0RB0RG_---1LF_1LA1LC_1RF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_84 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LB0LG_---1RF_1RA1RC_1LF1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_0RB0RG_---1LF_1LA1LC_1RF1RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_85 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB0LB_1RG1RC_1RA0RA_---1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB0RB_1LG1LC_1LA0LA_---1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_035_86 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB0LF_0LF1RE_0LA0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB0RF_0RF1LE_0RA0LG_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_87 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_0RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_0LE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_88 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_0RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_0LE1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_89 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_0RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_0LE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_90 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_0RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_0LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_91 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_1RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_1LE1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_92 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_1RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_1LE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_93 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LC0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RC0LG_1LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_94 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LG0RG_1RE1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RG0LG_1LE1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_95 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LG0RG_1RE1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RG0LG_1LE1RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_96 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_---1RA_1LG0RG_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_---1LA_1RG0LG_1LE1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_97 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_0LG1RA_1LC0RE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_0RG1LA_1RC0LE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_98 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_0RG1RA_1LC0RE_---1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_0LG1LA_1RC0LE_---1RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_035_99 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LB1LC_0RG1RA_1LC0RE_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_1RB1RC_0LG1LA_1RC0LE_---1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
