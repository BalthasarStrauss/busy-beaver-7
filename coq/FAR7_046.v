(* FAR7_046.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 46/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 17%uint63); (30%uint63, 3%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (6%uint63, 24%uint63); (31%uint63, 4%uint63); (32%uint63, 5%uint63); (6%uint63, 25%uint63); (6%uint63, 26%uint63); (6%uint63, 27%uint63); (6%uint63, 28%uint63); (6%uint63, 29%uint63); (6%uint63, 29%uint63); (33%uint63, 8%uint63); (34%uint63, 9%uint63); (35%uint63, 10%uint63); (7%uint63, 48%uint63); (36%uint63, 11%uint63); (37%uint63, 12%uint63); (38%uint63, 13%uint63); (38%uint63, 13%uint63); (14%uint63, 52%uint63); (15%uint63, 53%uint63); (16%uint63, 54%uint63); (18%uint63, 62%uint63); (19%uint63, 63%uint63); (20%uint63, 63%uint63); (21%uint63, 63%uint63); (21%uint63, 63%uint63); (30%uint63, 39%uint63); (30%uint63, 40%uint63); (30%uint63, 41%uint63); (30%uint63, 42%uint63); (30%uint63, 43%uint63); (30%uint63, 44%uint63); (30%uint63, 45%uint63); (30%uint63, 46%uint63); (30%uint63, 46%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (6%uint63, 22%uint63); (55%uint63, 57%uint63); (47%uint63, 48%uint63); (55%uint63, 57%uint63); (55%uint63, 57%uint63); (55%uint63, 57%uint63); (49%uint63, 48%uint63); (50%uint63, 48%uint63); (51%uint63, 48%uint63); (30%uint63, 41%uint63); (6%uint63, 27%uint63); (6%uint63, 61%uint63); (55%uint63, 57%uint63); (55%uint63, 57%uint63); (55%uint63, 57%uint63); (16%uint63, 54%uint63); (58%uint63, 48%uint63); (59%uint63, 48%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 14%uint63); (26%uint63, 3%uint63); (6%uint63, 17%uint63); (33%uint63, 5%uint63); (8%uint63, 18%uint63); (34%uint63, 7%uint63); (10%uint63, 28%uint63); (39%uint63, 9%uint63); (13%uint63, 35%uint63); (45%uint63, 11%uint63); (16%uint63, 37%uint63); (21%uint63, 38%uint63); (51%uint63, 12%uint63); (19%uint63, 14%uint63); (25%uint63, 44%uint63); (54%uint63, 15%uint63); (22%uint63, 14%uint63); (23%uint63, 14%uint63); (33%uint63, 29%uint63); (27%uint63, 52%uint63); (57%uint63, 20%uint63); (33%uint63, 31%uint63); (33%uint63, 32%uint63); (27%uint63, 52%uint63); (60%uint63, 24%uint63); (26%uint63, 43%uint63); (60%uint63, 24%uint63); (30%uint63, 14%uint63); (8%uint63, 56%uint63); (33%uint63, 36%uint63); (8%uint63, 58%uint63); (8%uint63, 59%uint63); (26%uint63, 49%uint63); (26%uint63, 53%uint63); (40%uint63, 14%uint63); (8%uint63, 59%uint63); (41%uint63, 14%uint63); (42%uint63, 14%uint63); (26%uint63, 55%uint63); (33%uint63, 46%uint63); (33%uint63, 47%uint63); (33%uint63, 50%uint63); (61%uint63, 17%uint63); (48%uint63, 14%uint63); (26%uint63, 63%uint63); (8%uint63, 59%uint63); (8%uint63, 59%uint63); (33%uint63, 50%uint63); (61%uint63, 17%uint63); (8%uint63, 59%uint63); (26%uint63, 63%uint63); (48%uint63, 14%uint63); (61%uint63, 17%uint63); (26%uint63, 63%uint63); (61%uint63, 17%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (26%uint63, 63%uint63); (34%uint63, 62%uint63); (10%uint63, 28%uint63); (61%uint63, 17%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (13%uint63, 3%uint63); (12%uint63, 30%uint63); (15%uint63, 4%uint63); (17%uint63, 5%uint63); (18%uint63, 6%uint63); (21%uint63, 7%uint63); (22%uint63, 8%uint63); (25%uint63, 9%uint63); (26%uint63, 10%uint63); (29%uint63, 11%uint63); (29%uint63, 11%uint63); (33%uint63, 31%uint63); (14%uint63, 34%uint63); (36%uint63, 32%uint63); (16%uint63, 38%uint63); (41%uint63, 35%uint63); (19%uint63, 40%uint63); (20%uint63, 43%uint63); (46%uint63, 37%uint63); (48%uint63, 39%uint63); (23%uint63, 47%uint63); (24%uint63, 49%uint63); (50%uint63, 42%uint63); (52%uint63, 44%uint63); (27%uint63, 51%uint63); (28%uint63, 53%uint63); (54%uint63, 45%uint63); (54%uint63, 45%uint63); (28%uint63, 53%uint63); (55%uint63, 57%uint63); (56%uint63, 62%uint63); (58%uint63, 62%uint63); (33%uint63, 31%uint63); (55%uint63, 57%uint63); (58%uint63, 62%uint63); (33%uint63, 31%uint63); (58%uint63, 62%uint63); (55%uint63, 57%uint63); (58%uint63, 62%uint63); (55%uint63, 57%uint63); (33%uint63, 31%uint63); (58%uint63, 62%uint63); (55%uint63, 57%uint63); (58%uint63, 62%uint63); (58%uint63, 62%uint63); (33%uint63, 31%uint63); (55%uint63, 57%uint63); (33%uint63, 31%uint63); (55%uint63, 57%uint63); (33%uint63, 31%uint63); (55%uint63, 57%uint63); (33%uint63, 31%uint63); (55%uint63, 57%uint63); (33%uint63, 31%uint63); (59%uint63, 34%uint63); (60%uint63, 34%uint63); (15%uint63, 4%uint63); (60%uint63, 34%uint63); (36%uint63, 61%uint63); (36%uint63, 63%uint63); (58%uint63, 62%uint63); (15%uint63, 4%uint63); (58%uint63, 62%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 8%uint63); (6%uint63, 11%uint63); (19%uint63, 14%uint63); (21%uint63, 15%uint63); (23%uint63, 16%uint63); (25%uint63, 17%uint63); (30%uint63, 38%uint63); (26%uint63, 18%uint63); (2%uint63, 8%uint63); (27%uint63, 20%uint63); (28%uint63, 22%uint63); (3%uint63, 8%uint63); (29%uint63, 24%uint63); (29%uint63, 24%uint63); (4%uint63, 8%uint63); (5%uint63, 8%uint63); (7%uint63, 8%uint63); (9%uint63, 8%uint63); (10%uint63, 8%uint63); (31%uint63, 38%uint63); (12%uint63, 8%uint63); (32%uint63, 38%uint63); (13%uint63, 8%uint63); (33%uint63, 38%uint63); (13%uint63, 8%uint63); (34%uint63, 38%uint63); (35%uint63, 38%uint63); (36%uint63, 38%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (30%uint63, 39%uint63); (30%uint63, 40%uint63); (30%uint63, 41%uint63); (30%uint63, 42%uint63); (30%uint63, 43%uint63); (30%uint63, 44%uint63); (30%uint63, 45%uint63); (30%uint63, 45%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (3%uint63, 8%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (19%uint63, 14%uint63); (23%uint63, 16%uint63); (23%uint63, 16%uint63); (23%uint63, 16%uint63); (23%uint63, 16%uint63); (23%uint63, 16%uint63); (23%uint63, 16%uint63); (26%uint63, 18%uint63); (26%uint63, 18%uint63); (26%uint63, 18%uint63); (26%uint63, 18%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 13%uint63); (38%uint63, 3%uint63); (30%uint63, 14%uint63); (49%uint63, 5%uint63); (31%uint63, 17%uint63); (32%uint63, 21%uint63); (33%uint63, 22%uint63); (34%uint63, 24%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (15%uint63, 13%uint63); (16%uint63, 13%uint63); (51%uint63, 6%uint63); (52%uint63, 7%uint63); (18%uint63, 13%uint63); (52%uint63, 8%uint63); (52%uint63, 9%uint63); (52%uint63, 10%uint63); (19%uint63, 13%uint63); (20%uint63, 13%uint63); (52%uint63, 11%uint63); (23%uint63, 13%uint63); (52%uint63, 12%uint63); (52%uint63, 12%uint63); (25%uint63, 13%uint63); (26%uint63, 13%uint63); (26%uint63, 13%uint63); (49%uint63, 45%uint63); (49%uint63, 50%uint63); (49%uint63, 53%uint63); (49%uint63, 54%uint63); (49%uint63, 54%uint63); (49%uint63, 54%uint63); (49%uint63, 54%uint63); (49%uint63, 54%uint63); (41%uint63, 39%uint63); (57%uint63, 59%uint63); (58%uint63, 60%uint63); (41%uint63, 40%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (58%uint63, 60%uint63); (31%uint63, 56%uint63); (41%uint63, 42%uint63); (41%uint63, 43%uint63); (41%uint63, 44%uint63); (46%uint63, 39%uint63); (31%uint63, 56%uint63); (47%uint63, 39%uint63); (48%uint63, 39%uint63); (31%uint63, 56%uint63); (31%uint63, 56%uint63); (58%uint63, 60%uint63); (18%uint63, 13%uint63); (49%uint63, 45%uint63); (49%uint63, 45%uint63); (62%uint63, 13%uint63); (63%uint63, 13%uint63); (41%uint63, 55%uint63); (52%uint63, 7%uint63); (52%uint63, 7%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 11%uint63); (21%uint63, 12%uint63); (22%uint63, 13%uint63); (23%uint63, 14%uint63); (24%uint63, 15%uint63); (25%uint63, 16%uint63); (26%uint63, 17%uint63); (27%uint63, 18%uint63); (28%uint63, 19%uint63); (29%uint63, 20%uint63); (29%uint63, 20%uint63); (2%uint63, 51%uint63); (3%uint63, 51%uint63); (4%uint63, 51%uint63); (5%uint63, 51%uint63); (6%uint63, 51%uint63); (7%uint63, 51%uint63); (8%uint63, 51%uint63); (9%uint63, 51%uint63); (10%uint63, 51%uint63); (10%uint63, 51%uint63); (30%uint63, 38%uint63); (31%uint63, 39%uint63); (32%uint63, 55%uint63); (33%uint63, 58%uint63); (34%uint63, 59%uint63); (35%uint63, 61%uint63); (36%uint63, 63%uint63); (37%uint63, 63%uint63); (37%uint63, 63%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (30%uint63, 38%uint63); (40%uint63, 51%uint63); (41%uint63, 51%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (57%uint63, 13%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (23%uint63, 14%uint63); (29%uint63, 20%uint63); (60%uint63, 51%uint63); (62%uint63, 51%uint63); (42%uint63, 51%uint63); (48%uint63, 51%uint63); (48%uint63, 51%uint63); (25%uint63, 49%uint63); (43%uint63, 51%uint63); (25%uint63, 50%uint63); (31%uint63, 39%uint63); (44%uint63, 51%uint63); (45%uint63, 51%uint63); (27%uint63, 52%uint63); (46%uint63, 51%uint63); (27%uint63, 53%uint63); (47%uint63, 51%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 2%uint63); (7%uint63, 3%uint63); (9%uint63, 5%uint63); (19%uint63, 8%uint63); (14%uint63, 10%uint63); (49%uint63, 11%uint63); (50%uint63, 12%uint63); (6%uint63, 13%uint63); (56%uint63, 16%uint63); (22%uint63, 15%uint63); (6%uint63, 18%uint63); (6%uint63, 20%uint63); (27%uint63, 17%uint63); (56%uint63, 21%uint63); (29%uint63, 28%uint63); (6%uint63, 26%uint63); (39%uint63, 23%uint63); (27%uint63, 24%uint63); (33%uint63, 30%uint63); (27%uint63, 25%uint63); (6%uint63, 46%uint63); (56%uint63, 35%uint63); (45%uint63, 31%uint63); (40%uint63, 37%uint63); (41%uint63, 38%uint63); (27%uint63, 34%uint63); (50%uint63, 47%uint63); (57%uint63, 36%uint63); (56%uint63, 51%uint63); (6%uint63, 32%uint63); (22%uint63, 42%uint63); (48%uint63, 17%uint63); (33%uint63, 61%uint63); (41%uint63, 54%uint63); (6%uint63, 46%uint63); (57%uint63, 36%uint63); (45%uint63, 43%uint63); (45%uint63, 44%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (56%uint63, 16%uint63); (29%uint63, 28%uint63); (22%uint63, 42%uint63); (22%uint63, 42%uint63); (56%uint63, 62%uint63); (27%uint63, 52%uint63); (6%uint63, 20%uint63); (50%uint63, 47%uint63); (63%uint63, 30%uint63); (63%uint63, 30%uint63); (6%uint63, 46%uint63); (41%uint63, 54%uint63); (45%uint63, 31%uint63); (45%uint63, 55%uint63); (22%uint63, 42%uint63); (63%uint63, 30%uint63); (56%uint63, 51%uint63); (27%uint63, 34%uint63); (27%uint63, 34%uint63); (27%uint63, 34%uint63); (6%uint63, 32%uint63); (6%uint63, 46%uint63); (33%uint63, 61%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 24%uint63); (56%uint63, 4%uint63); (58%uint63, 5%uint63); (6%uint63, 25%uint63); (7%uint63, 26%uint63); (58%uint63, 8%uint63); (58%uint63, 10%uint63); (9%uint63, 29%uint63); (58%uint63, 12%uint63); (11%uint63, 31%uint63); (58%uint63, 14%uint63); (13%uint63, 32%uint63); (58%uint63, 16%uint63); (15%uint63, 35%uint63); (58%uint63, 18%uint63); (17%uint63, 39%uint63); (58%uint63, 19%uint63); (20%uint63, 43%uint63); (20%uint63, 43%uint63); (58%uint63, 19%uint63); (58%uint63, 36%uint63); (58%uint63, 37%uint63); (58%uint63, 38%uint63); (21%uint63, 24%uint63); (22%uint63, 24%uint63); (23%uint63, 24%uint63); (58%uint63, 44%uint63); (58%uint63, 50%uint63); (27%uint63, 24%uint63); (58%uint63, 50%uint63); (28%uint63, 24%uint63); (30%uint63, 24%uint63); (58%uint63, 50%uint63); (58%uint63, 50%uint63); (33%uint63, 24%uint63); (40%uint63, 26%uint63); (41%uint63, 26%uint63); (42%uint63, 26%uint63); (34%uint63, 24%uint63); (58%uint63, 51%uint63); (58%uint63, 53%uint63); (58%uint63, 55%uint63); (34%uint63, 24%uint63); (49%uint63, 26%uint63); (61%uint63, 25%uint63); (63%uint63, 25%uint63); (52%uint63, 29%uint63); (54%uint63, 29%uint63); (58%uint63, 55%uint63); (57%uint63, 26%uint63); (11%uint63, 31%uint63); (58%uint63, 59%uint63); (11%uint63, 31%uint63); (58%uint63, 60%uint63); (11%uint63, 31%uint63); (56%uint63, 45%uint63); (58%uint63, 55%uint63); (56%uint63, 46%uint63); (13%uint63, 32%uint63); (13%uint63, 32%uint63); (58%uint63, 47%uint63); (54%uint63, 29%uint63); (58%uint63, 48%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 7%uint63); (10%uint63, 11%uint63); (8%uint63, 32%uint63); (33%uint63, 6%uint63); (14%uint63, 13%uint63); (12%uint63, 30%uint63); (34%uint63, 9%uint63); (44%uint63, 18%uint63); (16%uint63, 32%uint63); (19%uint63, 39%uint63); (15%uint63, 57%uint63); (22%uint63, 40%uint63); (26%uint63, 32%uint63); (56%uint63, 17%uint63); (34%uint63, 37%uint63); (59%uint63, 24%uint63); (25%uint63, 47%uint63); (23%uint63, 57%uint63); (28%uint63, 13%uint63); (29%uint63, 13%uint63); (27%uint63, 57%uint63); (61%uint63, 31%uint63); (38%uint63, 60%uint63); (35%uint63, 57%uint63); (34%uint63, 54%uint63); (62%uint63, 36%uint63); (41%uint63, 32%uint63); (42%uint63, 32%uint63); (45%uint63, 30%uint63); (59%uint63, 58%uint63); (10%uint63, 11%uint63); (33%uint63, 20%uint63); (33%uint63, 21%uint63); (63%uint63, 51%uint63); (59%uint63, 58%uint63); (44%uint63, 18%uint63); (46%uint63, 57%uint63); (52%uint63, 30%uint63); (53%uint63, 30%uint63); (34%uint63, 54%uint63); (34%uint63, 54%uint63); (29%uint63, 13%uint63); (26%uint63, 32%uint63); (15%uint63, 57%uint63); (63%uint63, 51%uint63); (55%uint63, 30%uint63); (29%uint63, 13%uint63); (29%uint63, 13%uint63); (29%uint63, 13%uint63); (59%uint63, 58%uint63); (15%uint63, 57%uint63); (15%uint63, 57%uint63); (44%uint63, 18%uint63); (15%uint63, 57%uint63); (33%uint63, 43%uint63); (10%uint63, 11%uint63); (38%uint63, 60%uint63); (26%uint63, 32%uint63); (55%uint63, 30%uint63); (33%uint63, 48%uint63); (33%uint63, 49%uint63); (33%uint63, 50%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 8%uint63); (10%uint63, 11%uint63); (7%uint63, 25%uint63); (30%uint63, 6%uint63); (14%uint63, 13%uint63); (31%uint63, 9%uint63); (12%uint63, 32%uint63); (37%uint63, 19%uint63); (15%uint63, 25%uint63); (18%uint63, 49%uint63); (16%uint63, 42%uint63); (20%uint63, 50%uint63); (24%uint63, 25%uint63); (31%uint63, 38%uint63); (51%uint63, 17%uint63); (48%uint63, 28%uint63); (21%uint63, 42%uint63); (27%uint63, 52%uint63); (26%uint63, 42%uint63); (55%uint63, 35%uint63); (33%uint63, 13%uint63); (34%uint63, 13%uint63); (31%uint63, 53%uint63); (10%uint63, 11%uint63); (56%uint63, 44%uint63); (29%uint63, 42%uint63); (36%uint63, 62%uint63); (57%uint63, 60%uint63); (30%uint63, 22%uint63); (30%uint63, 23%uint63); (61%uint63, 32%uint63); (39%uint63, 25%uint63); (40%uint63, 25%uint63); (48%uint63, 59%uint63); (41%uint63, 42%uint63); (24%uint63, 25%uint63); (37%uint63, 19%uint63); (31%uint63, 53%uint63); (31%uint63, 53%uint63); (57%uint63, 60%uint63); (10%uint63, 11%uint63); (58%uint63, 13%uint63); (48%uint63, 59%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (63%uint63, 13%uint63); (24%uint63, 25%uint63); (61%uint63, 32%uint63); (61%uint63, 32%uint63); (30%uint63, 43%uint63); (61%uint63, 32%uint63); (37%uint63, 19%uint63); (63%uint63, 13%uint63); (30%uint63, 45%uint63); (30%uint63, 46%uint63); (30%uint63, 47%uint63); (40%uint63, 25%uint63); (36%uint63, 62%uint63); (48%uint63, 59%uint63); (16%uint63, 42%uint63); (61%uint63, 32%uint63); (40%uint63, 25%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (5%uint63, 3%uint63); (4%uint63, 7%uint63); (9%uint63, 10%uint63); (8%uint63, 25%uint63); (37%uint63, 6%uint63); (14%uint63, 13%uint63); (12%uint63, 30%uint63); (38%uint63, 11%uint63); (18%uint63, 25%uint63); (16%uint63, 46%uint63); (42%uint63, 15%uint63); (17%uint63, 36%uint63); (19%uint63, 49%uint63); (28%uint63, 25%uint63); (21%uint63, 53%uint63); (27%uint63, 36%uint63); (55%uint63, 20%uint63); (38%uint63, 43%uint63); (29%uint63, 36%uint63); (52%uint63, 24%uint63); (34%uint63, 36%uint63); (31%uint63, 13%uint63); (32%uint63, 13%uint63); (26%uint63, 53%uint63); (54%uint63, 10%uint63); (45%uint63, 36%uint63); (62%uint63, 33%uint63); (38%uint63, 58%uint63); (63%uint63, 44%uint63); (12%uint63, 30%uint63); (47%uint63, 25%uint63); (48%uint63, 25%uint63); (52%uint63, 50%uint63); (63%uint63, 56%uint63); (57%uint63, 13%uint63); (54%uint63, 10%uint63); (37%uint63, 22%uint63); (37%uint63, 23%uint63); (59%uint63, 13%uint63); (60%uint63, 13%uint63); (61%uint63, 13%uint63); (28%uint63, 25%uint63); (42%uint63, 15%uint63); (52%uint63, 50%uint63); (63%uint63, 56%uint63); (12%uint63, 30%uint63); (38%uint63, 58%uint63); (38%uint63, 58%uint63); (12%uint63, 30%uint63); (26%uint63, 53%uint63); (61%uint63, 13%uint63); (28%uint63, 25%uint63); (12%uint63, 30%uint63); (18%uint63, 25%uint63); (37%uint63, 35%uint63); (52%uint63, 50%uint63); (48%uint63, 25%uint63); (42%uint63, 15%uint63); (48%uint63, 25%uint63); (48%uint63, 25%uint63); (48%uint63, 25%uint63); (37%uint63, 39%uint63); (37%uint63, 40%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (12%uint63, 3%uint63); (7%uint63, 11%uint63); (13%uint63, 6%uint63); (15%uint63, 20%uint63); (16%uint63, 17%uint63); (13%uint63, 10%uint63); (24%uint63, 44%uint63); (26%uint63, 47%uint63); (19%uint63, 21%uint63); (15%uint63, 20%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (33%uint63, 47%uint63); (18%uint63, 6%uint63); (13%uint63, 22%uint63); (15%uint63, 20%uint63); (12%uint63, 14%uint63); (13%uint63, 27%uint63); (23%uint63, 38%uint63); (15%uint63, 20%uint63); (19%uint63, 21%uint63); (30%uint63, 6%uint63); (13%uint63, 28%uint63); (49%uint63, 47%uint63); (13%uint63, 29%uint63); (19%uint63, 21%uint63); (39%uint63, 34%uint63); (41%uint63, 35%uint63); (12%uint63, 25%uint63); (43%uint63, 36%uint63); (45%uint63, 37%uint63); (13%uint63, 31%uint63); (15%uint63, 20%uint63); (15%uint63, 20%uint63); (15%uint63, 20%uint63); (15%uint63, 20%uint63); (55%uint63, 56%uint63); (13%uint63, 27%uint63); (45%uint63, 37%uint63); (13%uint63, 27%uint63); (45%uint63, 37%uint63); (13%uint63, 27%uint63); (15%uint63, 20%uint63); (13%uint63, 27%uint63); (26%uint63, 47%uint63); (15%uint63, 20%uint63); (33%uint63, 47%uint63); (13%uint63, 32%uint63); (26%uint63, 47%uint63); (33%uint63, 47%uint63); (49%uint63, 47%uint63); (26%uint63, 47%uint63); (33%uint63, 47%uint63); (30%uint63, 6%uint63); (55%uint63, 56%uint63); (30%uint63, 6%uint63); (26%uint63, 47%uint63); (30%uint63, 6%uint63); (26%uint63, 47%uint63); (26%uint63, 47%uint63); (33%uint63, 47%uint63); (33%uint63, 47%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (6%uint63, 3%uint63); (27%uint63, 17%uint63); (13%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 7%uint63); (31%uint63, 21%uint63); (16%uint63, 8%uint63); (18%uint63, 9%uint63); (19%uint63, 10%uint63); (20%uint63, 11%uint63); (22%uint63, 12%uint63); (22%uint63, 12%uint63); (35%uint63, 23%uint63); (38%uint63, 24%uint63); (39%uint63, 25%uint63); (41%uint63, 26%uint63); (32%uint63, 50%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (46%uint63, 30%uint63); (33%uint63, 50%uint63); (46%uint63, 30%uint63); (34%uint63, 50%uint63); (36%uint63, 50%uint63); (37%uint63, 50%uint63); (40%uint63, 50%uint63); (53%uint63, 47%uint63); (42%uint63, 50%uint63); (45%uint63, 50%uint63); (45%uint63, 50%uint63); (57%uint63, 49%uint63); (48%uint63, 52%uint63); (48%uint63, 52%uint63); (48%uint63, 52%uint63); (57%uint63, 49%uint63); (48%uint63, 52%uint63); (48%uint63, 52%uint63); (57%uint63, 49%uint63); (57%uint63, 49%uint63); (48%uint63, 52%uint63); (57%uint63, 49%uint63); (48%uint63, 52%uint63); (57%uint63, 49%uint63); (57%uint63, 49%uint63); (48%uint63, 52%uint63); (57%uint63, 49%uint63); (51%uint63, 50%uint63); (57%uint63, 54%uint63); (55%uint63, 50%uint63); (63%uint63, 4%uint63); (59%uint63, 52%uint63); (33%uint63, 50%uint63); (53%uint63, 47%uint63); (60%uint63, 50%uint63); (61%uint63, 52%uint63); (18%uint63, 9%uint63); (53%uint63, 47%uint63); (15%uint63, 7%uint63); (57%uint63, 54%uint63); (61%uint63, 52%uint63); (57%uint63, 54%uint63); (20%uint63, 11%uint63); (35%uint63, 23%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_046_00 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LE1LD_0LE0LD_0RF0RA_1LB1RD_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RE1RD_0RE0RD_0LF0LA_1RB1LD_1LF---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_01 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LG1LD_0RE0LA_1RC0RF_0LB---_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RG1RD_0LE0RA_1LC0LF_0RB---_1LA0RG") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_02 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RA0LD_1LE1LF_1LB1LF_1LC0RB_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LA0RD_1RE1RF_1RB1RF_1RC0LB_---1LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_03 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RE0LD_1LC0RF_0RA1RD_0LB---_1RE0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0RC1LG_1LE0RD_1RC0LF_0LA1LD_0RB---_1LE0RA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_04 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LE_1RE0RG_1LG0RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RE_1LE0LG_1RG0LF_0LD1LA_0RC1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_05 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RB_1RE0LF_0LD1RC_1LG0LE_1RA0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LB_1LE0RF_0RD1LC_1RG0RE_1LA0RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_06 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LF_1LE0LE_1RF0LC_1RA1LD_0RE1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1RF_1RE0RE_1LF0RC_1LA1RD_0LE1LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_07 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LA_1LE0LE_1RF1LD_0RA1RF_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RA_1RE0RE_1LF1RD_0LA1LF_0RG1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_08 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LG_1LE0LE_1RF1LD_0RA1RF_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RG_1RE0RE_1LF1RD_0LA1LF_0RG1LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LE_1LE0LE_1RF1LD_0RA0LA_0LA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RE_1RE0RE_1LF1RD_0LA0RA_0RA1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RG_1LE0RC_1LF0LE_1RA0LD_1LF0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC---_1LD1LG_1RE0LC_1RF0RE_1LA0RD_1RF0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_11 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD1RF_1LE0LD_1LB1LD_---1RE_1RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD1LF_1RE0RD_1RB1RD_---1LE_1LA0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE0LD_0RF1LC_---0LA_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE0RD_0LF1RC_---0RA_0LA1LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_13 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RA_1LB1LE_0LF0LE_0LD0RA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD1LA_1RB1RE_0RF0RE_0RD0LA_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_14 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RA_1LB1LE_0LF0LE_0LD0RG_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD1LA_1RB1RE_0RF0RE_0RD0LG_1LB---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_15 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LB1RD_1RC0LF_1LD0LD_0RA0RF_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RB1LD_1LC0RF_1RD0RD_0LA0LF_1RA---") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_16 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RC_1LE0RA_0RF1LF_0LD0LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LC_1RE0LA_0LF1RF_0RD0RA_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_17 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RC_1LE0RA_0RF1LF_0LD0LA_1RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LC_1RE0LA_0LF1RF_0RD0RA_1LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_18 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE0RA_0RF1LF_0LD0LA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LF_1RE0LA_0LF1RF_0RD0RA_0LC---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_19 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE0RA_0RF1LF_0LD0LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LF_1RE0LA_0LF1RF_0RD0RA_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE0RA_0RF1LF_0LD0LA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LF_1RE0LA_0LF1RF_0RD0RA_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_21 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RB_1LE0LD_1RF0LC_0RE0RA_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD1LB_1RE0RD_1LF0RC_0LE0LA_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_22 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RD_1LE---_0LF0LB_1LG0RB_1RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1LD_1RE---_0RF0RB_1RG0LB_1LA0LE") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_23 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0RA_1LE---_1LF1RG_1LA0LC_1RE0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LA_0LD0LA_1RE---_1RF1LG_1RA0RC_1LE0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_24 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RB_1LE0RF_0LE0LF_0LA0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LB_1RE0LF_0RE0RF_0RA0RD_0RC---") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w20000_n64 mir=True *)
Lemma nonhalt_046_25 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LC_1LE0RB_1LF0LE_0LA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD1RC_1RE0LB_1RF0RE_0RA0RD_0LF---") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_26 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1RE_1LE0LD_1RF0LF_1LD0RB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD1LE_1RE0RD_1LF0RF_1RD0LB_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_27 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1RF_1LE1RC_1LF1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD1LF_1RE1LC_1RF1RE_1LA0RF_---0LD") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_28 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RE_0LE0LB_1RA0LF_1LE0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0LE_0RE0RB_1LA0RF_1RE0RC_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_29 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RE_0LE1LD_1RA0LF_1LE0LC_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0LE_0RE1RD_1LA0RF_1RE0RC_0RA---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_30 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1LE_0LE0LC_1RA0LF_1LB0RB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1RE_0RE0RC_1LA0RF_1RB0LB_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_31 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LC0RD_0LE0LD_1RA0LF_1LD1LA_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LE_1RC0LD_0RE0RD_1LA0RF_1RD1RA_---0LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_32 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LF_1LB0LD_1RA0LC_1LA---_1RE0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RF_1RB0RD_1LA0RC_1RA---_1LE0LF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_33 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LE0RD_0LG0LA_0LD---_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LE_1LD0RF_1RE0LD_0RG0RA_0RD---_1LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_34 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LC_0LE0RE_---1LF_0LG0LA_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RC_0RE0LE_---1RF_0RG0RA_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_35 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE---_1LA1LF_0LG0LA_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE---_1RA1RF_0RG0RA_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_36 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE0LA_1LA1LD_0LG---_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE0RA_1RA1RD_0RG---_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_37 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE0LA_1LA1LD_0LG---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE0RA_1RA1RD_0RG---_1LA1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_38 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE0LA_1LA1LD_0LG---_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE0RA_1RA1RD_0RG---_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_39 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE0LA_1LA1RF_0LG---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE0RA_1RA1LF_0RG---_1LA1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_40 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0RE0LA_1LA1LF_0LG---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0LE0RA_1RA1RF_0RG---_1LA1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_41 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LE0LF_1LF1LD_0LA1LB_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LA_0RE0RF_1RF1RD_0RA1RB_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_42 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA0RA_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_43 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA0LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA0RB_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_44 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA0LE_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_45 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA0RF_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA0LF_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_46 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA1LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA1RA_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_47 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA1LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA1RB_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_48 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RA1LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LA1RD_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_49 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RB0LB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LB0RB_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_50 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RB1LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_0LB1RD_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_51 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RE_0LE0LC_1RA0LD_1RF0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LE_0RE0RC_1LA0RD_1LF0LE_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_52 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD1RA_1LE0RC_1LF0LE_0LB0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD1LA_1RE0LC_1RF0RE_0RB0RD_1LB---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_53 : ~halts (TM_from_str "1RB0RG_0RC0RG_0RD0RF_1LD1LE_0LF---_0LA1LF_1RA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC0LG_0LD0LF_1RD1RE_0RF---_0RA1RF_1LA0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_54 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LA0RD_1RA0LE_0LF0LD_1LD0LB_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1RB_1RA0LD_1LA0RE_0RF0RD_1RD0RB_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_55 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD0LD_1RE0LC_0RF1LC_0RA0LE_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD0RD_1LE0RC_0LF1RC_0LA0RE_1LE---") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_56 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD0LD_1RE0LC_0RF1LC_0RA0RA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD0RD_1LE0RC_0LF1RC_0LA0LA_1LE---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_57 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD0LD_1RE0LC_0RF1LC_1LE0RA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD0RD_1LE0RC_0LF1RC_1RE0LA_1LE---") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_58 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LC1RD_1RE0RF_1LB0LE_1RA1LE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1RF_0RC1LD_1LE0LF_1RB0RE_1LA1RE_---0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_59 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LC_0LE0RE_---1LF_0LG0LA_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RC_0RE0LE_---1RF_0RG0RA_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_60 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LE_0LE---_1LA1LF_0LE0LA_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RE_0RE---_1RA1RF_0RE0RA_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_61 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LE_0LE---_1LA1LF_0LG0LA_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RE_0RE---_1RA1RF_0RG0RA_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_62 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LE_0LE0LA_1LA0RF_0LC---_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RE_0RE0RA_1RA0LF_0RC---_1LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_63 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LD_0LE1LF_1LC1RE_1RF0RA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RD_0RE1RF_1RC1LE_1LF0LA_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_64 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LD_1LE1LF_1RB0LD_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RD_1RE1RF_1LB0RD_0RD0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_65 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LD_1LE1LF_1RB0RD_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RD_1RE1RF_1LB0LD_0RD0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_66 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LE_1LC1RD_0LD1LF_1RF0RA_1LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RE_1RC1LD_0RD1RF_1LF0LA_1RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_67 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LF_1LE0RD_0LG0LA_0LD---_1RA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RF_1RE0LD_0RG0RA_0RD---_1LA0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_68 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0RF_1LE1LF_1RF0LD_0LE0RA_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0LF_1RE1RF_1LF0RD_0RE0LA_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_69 : ~halts (TM_from_str "1RB0RG_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LB_0RD1LF_1RE0LB_0RA0RD_0LD---_0RC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_70 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0LD_1RE0RA_0LF---_1LC1LF_1RC1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LC_1LD0RD_1LE0LA_0RF---_1RC1RF_1LC1LB") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_71 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1RB_1LE0RA_0LA0LF_1LC0LE_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD1LB_1RE0LA_0RA0RF_1RC0RE_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_046_72 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RF_0LE0LA_1RA0LC_1RC0RB_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LF_0RE0RA_1LA0RC_1LC0LB_0LD---") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_73 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LD_1LE1LF_1RB0LD_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RD_1RE1RF_1LB0RD_0RD0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_74 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LD_1LE1LF_1RB0LD_1LB0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RD_1RE1RF_1LB0RD_1RB0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_75 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LD_1LE1LF_1RB0RD_0LD0LA_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RD_1RE1RF_1LB0LD_0RD0RA_1LA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_76 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LD_0LE0RB_1LA0LC_1RG---_0RD0LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RD_0RE0LB_1RA0RC_1LG---_0LD0RA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_77 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_0LE0LA_1LA1LD_1RB---_1RA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RE_0RE0RA_1RA1RD_1LB---_1LA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_78 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_0LE0LA_1LA1LD_1RB---_1RA1LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RE_0RE0RA_1RA1RD_1LB---_1LA1RD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_79 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_0LE0LA_1LA1LD_1RB---_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RE_0RE0RA_1RA1RD_1LB---_1LA1LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_80 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0RA_1LE0LA_0LA0LD_0LC0LF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0LA_1RE0RA_0RA0RD_0RC0RF_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_81 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD1RG_1LE0LD_1LA1LD_---0RB_1RE1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD1LG_1RE0RD_1RA1RD_---0LB_1LE1LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_82 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0LE_0LE0LF_1RA0RF_0LC0LA_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0RE_0RE0RF_1LA0LF_0RC0RA_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_83 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LA_0LE0RA_1LF0LE_1RA0LD_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD0RA_0RE0LA_1RF0RE_1LA0RD_0LF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_84 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF0LD_0LC0LE_1LD0RA_0RB1RA_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RB1LC_1LF0RD_0RC0RE_1RD0LA_0LB1LA_0RF---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_85 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF0LD_0LC0LE_1LD0RA_0RB1RA_1LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RB1LC_1LF0RD_0RC0RE_1RD0LA_0LB1LA_1RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_86 : ~halts (TM_from_str "1RB0RG_1LC---_0RE1RD_0LE0RC_1LF1RE_1LG0LD_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC---_0LE1LD_0RE0LC_1RF1LE_1RG0RD_1LA0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_87 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RA1RD_---1LE_0RF0LF_1LB0RC_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LA1LD_---1RE_0LF0RF_1RB0LC_1LE0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_88 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_---0RE_1RF1RD_1RA0LB_0RA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1RB_---0LE_1LF1LD_1LA0RB_0LA1RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_89 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LD_1LB0RE_1LB0RF_1RA1LC_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1RD_1RB0LE_1RB0LF_1LA1RC_---0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_90 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RE1LD_0LB1LA_1RA0RF_0RE1LC_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LE1RD_0RB1RA_1LA0LF_0LE1RC_---1LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_046_91 : ~halts (TM_from_str "1RB0RG_1LC0LC_0LE0RD_1RF1LB_1LD0LD_1RA1RF_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RC_0RE0LD_1LF1RB_1RD0RD_1LA1LF_---0RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_92 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LA0RD_0LF1RE_1RF1RA_1LG---_1RA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RC_1RA0LD_0RF1LE_1LF1LA_1RG---_1LA1RB") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_93 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RA0LD_1RE0LF_0RC---_1RE1LB_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RC_1LA0RD_1LE0RF_0LC---_1LE1RB_0RC0LD") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_94 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RA0LD_1RE0LF_0RC---_1RE1LB_0LC0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RC_1LA0RD_1LE0RF_0LC---_1LE1RB_0RC0LF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_95 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LD0LB_1RE1LC_1RF---_1RA0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RD_0RD0RB_1LE1RC_1LF---_1LA0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_96 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_1LE0LC_0LB0RF_0RA0RB_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0RD_1RE0RC_0RB0LF_0LA0LB_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_046_97 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LA1RD_0LB0RE_1RF0RA_0RB1RD_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_0RA1LD_0RB0LE_1LF0LA_0LB1LD_0RD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_98 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE0RD_---0RB_1LF1RG_0LG0LA_1RA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_0RE0LD_---0LB_1RF1LG_0RG0RA_1LA0LC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_046_99 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LF0RD_0RA1LE_0LB0LA_1RD1RF_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LG_1RC0RE_0RF0LD_0LA1RE_0RB0RA_1LD1LF_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
