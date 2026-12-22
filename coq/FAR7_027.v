(* FAR7_027.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 27/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (11%uint63, 3%uint63); (28%uint63, 4%uint63); (53%uint63, 5%uint63); (53%uint63, 10%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (33%uint63, 12%uint63); (34%uint63, 13%uint63); (53%uint63, 25%uint63); (6%uint63, 18%uint63); (38%uint63, 14%uint63); (39%uint63, 15%uint63); (56%uint63, 16%uint63); (57%uint63, 17%uint63); (53%uint63, 19%uint63); (53%uint63, 20%uint63); (34%uint63, 50%uint63); (53%uint63, 31%uint63); (53%uint63, 32%uint63); (48%uint63, 23%uint63); (49%uint63, 24%uint63); (39%uint63, 26%uint63); (39%uint63, 27%uint63); (53%uint63, 52%uint63); (57%uint63, 29%uint63); (57%uint63, 30%uint63); (6%uint63, 35%uint63); (53%uint63, 36%uint63); (53%uint63, 37%uint63); (53%uint63, 25%uint63); (53%uint63, 25%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (34%uint63, 51%uint63); (53%uint63, 44%uint63); (53%uint63, 45%uint63); (6%uint63, 18%uint63); (6%uint63, 18%uint63); (49%uint63, 42%uint63); (49%uint63, 43%uint63); (39%uint63, 46%uint63); (39%uint63, 47%uint63); (53%uint63, 25%uint63); (53%uint63, 25%uint63); (57%uint63, 58%uint63); (57%uint63, 60%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (39%uint63, 62%uint63); (39%uint63, 62%uint63); (53%uint63, 52%uint63); (6%uint63, 35%uint63); (49%uint63, 43%uint63); (49%uint63, 43%uint63); (6%uint63, 59%uint63); (6%uint63, 61%uint63); (53%uint63, 37%uint63); (34%uint63, 51%uint63); (53%uint63, 37%uint63); (34%uint63, 51%uint63); (57%uint63, 17%uint63); (49%uint63, 24%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (13%uint63, 12%uint63); (3%uint63, 19%uint63); (14%uint63, 23%uint63); (15%uint63, 24%uint63); (16%uint63, 28%uint63); (17%uint63, 29%uint63); (18%uint63, 30%uint63); (20%uint63, 34%uint63); (21%uint63, 35%uint63); (22%uint63, 36%uint63); (22%uint63, 36%uint63); (3%uint63, 25%uint63); (13%uint63, 39%uint63); (13%uint63, 40%uint63); (13%uint63, 41%uint63); (13%uint63, 42%uint63); (13%uint63, 43%uint63); (13%uint63, 44%uint63); (4%uint63, 52%uint63); (13%uint63, 45%uint63); (13%uint63, 46%uint63); (13%uint63, 46%uint63); (3%uint63, 26%uint63); (3%uint63, 27%uint63); (5%uint63, 61%uint63); (6%uint63, 62%uint63); (7%uint63, 62%uint63); (3%uint63, 31%uint63); (3%uint63, 32%uint63); (3%uint63, 33%uint63); (8%uint63, 62%uint63); (9%uint63, 62%uint63); (10%uint63, 62%uint63); (3%uint63, 37%uint63); (3%uint63, 38%uint63); (3%uint63, 38%uint63); (11%uint63, 62%uint63); (11%uint63, 62%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (3%uint63, 25%uint63); (55%uint63, 24%uint63); (55%uint63, 24%uint63); (55%uint63, 24%uint63); (55%uint63, 24%uint63); (18%uint63, 30%uint63); (47%uint63, 52%uint63); (22%uint63, 36%uint63); (55%uint63, 24%uint63); (13%uint63, 41%uint63); (55%uint63, 24%uint63); (55%uint63, 24%uint63); (18%uint63, 30%uint63); (18%uint63, 30%uint63); (18%uint63, 30%uint63); (48%uint63, 52%uint63); (49%uint63, 52%uint63); (51%uint63, 62%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 7%uint63); (3%uint63, 9%uint63); (3%uint63, 10%uint63); (22%uint63, 8%uint63); (4%uint63, 12%uint63); (25%uint63, 14%uint63); (4%uint63, 15%uint63); (4%uint63, 17%uint63); (3%uint63, 18%uint63); (11%uint63, 53%uint63); (3%uint63, 19%uint63); (28%uint63, 20%uint63); (13%uint63, 54%uint63); (3%uint63, 21%uint63); (16%uint63, 55%uint63); (4%uint63, 23%uint63); (4%uint63, 24%uint63); (28%uint63, 27%uint63); (4%uint63, 26%uint63); (3%uint63, 35%uint63); (31%uint63, 62%uint63); (32%uint63, 62%uint63); (3%uint63, 36%uint63); (33%uint63, 62%uint63); (28%uint63, 40%uint63); (3%uint63, 47%uint63); (3%uint63, 37%uint63); (3%uint63, 38%uint63); (3%uint63, 52%uint63); (3%uint63, 56%uint63); (3%uint63, 56%uint63); (3%uint63, 48%uint63); (4%uint63, 41%uint63); (4%uint63, 45%uint63); (4%uint63, 46%uint63); (4%uint63, 49%uint63); (3%uint63, 48%uint63); (28%uint63, 40%uint63); (29%uint63, 55%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (30%uint63, 55%uint63); (60%uint63, 62%uint63); (4%uint63, 61%uint63); (4%uint63, 49%uint63); (60%uint63, 62%uint63); (63%uint63, 20%uint63); (63%uint63, 20%uint63); (4%uint63, 26%uint63); (22%uint63, 57%uint63); (22%uint63, 58%uint63); (22%uint63, 59%uint63); (4%uint63, 26%uint63); (25%uint63, 42%uint63); (25%uint63, 43%uint63); (25%uint63, 44%uint63); (3%uint63, 56%uint63); (34%uint63, 55%uint63); (22%uint63, 59%uint63); (3%uint63, 47%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (9%uint63, 2%uint63); (10%uint63, 3%uint63); (12%uint63, 4%uint63); (14%uint63, 5%uint63); (15%uint63, 6%uint63); (25%uint63, 7%uint63); (28%uint63, 11%uint63); (8%uint63, 20%uint63); (8%uint63, 21%uint63); (8%uint63, 23%uint63); (42%uint63, 13%uint63); (8%uint63, 24%uint63); (46%uint63, 16%uint63); (8%uint63, 27%uint63); (8%uint63, 33%uint63); (46%uint63, 16%uint63); (10%uint63, 30%uint63); (10%uint63, 31%uint63); (10%uint63, 32%uint63); (9%uint63, 17%uint63); (9%uint63, 18%uint63); (10%uint63, 34%uint63); (9%uint63, 19%uint63); (9%uint63, 22%uint63); (8%uint63, 41%uint63); (10%uint63, 40%uint63); (9%uint63, 26%uint63); (8%uint63, 47%uint63); (10%uint63, 45%uint63); (12%uint63, 35%uint63); (12%uint63, 36%uint63); (12%uint63, 37%uint63); (9%uint63, 29%uint63); (12%uint63, 39%uint63); (14%uint63, 49%uint63); (14%uint63, 50%uint63); (14%uint63, 51%uint63); (10%uint63, 53%uint63); (14%uint63, 52%uint63); (12%uint63, 43%uint63); (9%uint63, 38%uint63); (8%uint63, 55%uint63); (14%uint63, 54%uint63); (10%uint63, 53%uint63); (12%uint63, 48%uint63); (8%uint63, 55%uint63); (9%uint63, 44%uint63); (14%uint63, 54%uint63); (15%uint63, 59%uint63); (15%uint63, 60%uint63); (15%uint63, 61%uint63); (15%uint63, 62%uint63); (12%uint63, 48%uint63); (15%uint63, 62%uint63); (9%uint63, 44%uint63); (28%uint63, 63%uint63); (28%uint63, 63%uint63); (28%uint63, 63%uint63); (25%uint63, 56%uint63); (25%uint63, 57%uint63); (25%uint63, 58%uint63); (25%uint63, 58%uint63); (42%uint63, 13%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 4%uint63); (2%uint63, 3%uint63); (18%uint63, 7%uint63); (9%uint63, 47%uint63); (2%uint63, 6%uint63); (30%uint63, 8%uint63); (13%uint63, 47%uint63); (14%uint63, 47%uint63); (2%uint63, 10%uint63); (32%uint63, 19%uint63); (33%uint63, 20%uint63); (34%uint63, 21%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (44%uint63, 31%uint63); (17%uint63, 47%uint63); (2%uint63, 15%uint63); (2%uint63, 22%uint63); (51%uint63, 47%uint63); (52%uint63, 47%uint63); (53%uint63, 47%uint63); (30%uint63, 16%uint63); (35%uint63, 47%uint63); (36%uint63, 47%uint63); (37%uint63, 47%uint63); (38%uint63, 47%uint63); (49%uint63, 45%uint63); (50%uint63, 46%uint63); (50%uint63, 46%uint63); (2%uint63, 39%uint63); (54%uint63, 47%uint63); (2%uint63, 40%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 27%uint63); (2%uint63, 28%uint63); (2%uint63, 29%uint63); (2%uint63, 29%uint63); (30%uint63, 23%uint63); (30%uint63, 24%uint63); (30%uint63, 25%uint63); (30%uint63, 26%uint63); (38%uint63, 47%uint63); (2%uint63, 48%uint63); (60%uint63, 47%uint63); (60%uint63, 47%uint63); (9%uint63, 61%uint63); (30%uint63, 43%uint63); (2%uint63, 55%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (2%uint63, 59%uint63); (30%uint63, 43%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (2%uint63, 59%uint63); (9%uint63, 61%uint63); (18%uint63, 7%uint63); (18%uint63, 7%uint63)].
Local Definition dfa_8 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 5%uint63); (2%uint63, 3%uint63); (17%uint63, 7%uint63); (2%uint63, 6%uint63); (10%uint63, 46%uint63); (29%uint63, 8%uint63); (13%uint63, 46%uint63); (14%uint63, 46%uint63); (30%uint63, 19%uint63); (2%uint63, 9%uint63); (31%uint63, 20%uint63); (32%uint63, 21%uint63); (2%uint63, 11%uint63); (2%uint63, 12%uint63); (40%uint63, 33%uint63); (18%uint63, 46%uint63); (2%uint63, 34%uint63); (2%uint63, 15%uint63); (50%uint63, 46%uint63); (51%uint63, 46%uint63); (52%uint63, 46%uint63); (48%uint63, 45%uint63); (49%uint63, 47%uint63); (49%uint63, 47%uint63); (35%uint63, 46%uint63); (36%uint63, 46%uint63); (37%uint63, 46%uint63); (38%uint63, 46%uint63); (2%uint63, 39%uint63); (2%uint63, 41%uint63); (2%uint63, 42%uint63); (2%uint63, 43%uint63); (53%uint63, 46%uint63); (29%uint63, 16%uint63); (2%uint63, 22%uint63); (2%uint63, 23%uint63); (2%uint63, 24%uint63); (2%uint63, 24%uint63); (29%uint63, 25%uint63); (2%uint63, 54%uint63); (29%uint63, 26%uint63); (29%uint63, 27%uint63); (29%uint63, 28%uint63); (38%uint63, 46%uint63); (63%uint63, 46%uint63); (10%uint63, 62%uint63); (63%uint63, 46%uint63); (2%uint63, 54%uint63); (2%uint63, 54%uint63); (2%uint63, 55%uint63); (2%uint63, 56%uint63); (2%uint63, 57%uint63); (2%uint63, 58%uint63); (29%uint63, 44%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (32%uint63, 21%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (17%uint63, 7%uint63); (10%uint63, 62%uint63); (2%uint63, 58%uint63)].
Local Definition dfa_9 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (8%uint63, 3%uint63); (9%uint63, 38%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (5%uint63, 14%uint63); (5%uint63, 15%uint63); (4%uint63, 10%uint63); (4%uint63, 11%uint63); (5%uint63, 22%uint63); (5%uint63, 23%uint63); (18%uint63, 38%uint63); (19%uint63, 38%uint63); (8%uint63, 12%uint63); (8%uint63, 13%uint63); (20%uint63, 38%uint63); (21%uint63, 38%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (4%uint63, 27%uint63); (8%uint63, 16%uint63); (8%uint63, 17%uint63); (5%uint63, 28%uint63); (5%uint63, 29%uint63); (5%uint63, 30%uint63); (5%uint63, 31%uint63); (8%uint63, 32%uint63); (8%uint63, 34%uint63); (8%uint63, 35%uint63); (8%uint63, 35%uint63); (36%uint63, 38%uint63); (5%uint63, 31%uint63); (37%uint63, 38%uint63); (37%uint63, 38%uint63); (4%uint63, 33%uint63); (4%uint63, 33%uint63); (44%uint63, 39%uint63); (45%uint63, 56%uint63); (47%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (5%uint63, 54%uint63); (4%uint63, 43%uint63); (4%uint63, 46%uint63); (5%uint63, 55%uint63); (4%uint63, 27%uint63); (4%uint63, 27%uint63); (60%uint63, 56%uint63); (61%uint63, 56%uint63); (62%uint63, 56%uint63); (63%uint63, 56%uint63); (63%uint63, 56%uint63); (8%uint63, 40%uint63); (8%uint63, 41%uint63); (45%uint63, 56%uint63); (5%uint63, 55%uint63); (5%uint63, 55%uint63); (5%uint63, 55%uint63); (4%uint63, 57%uint63); (4%uint63, 58%uint63); (4%uint63, 59%uint63); (4%uint63, 59%uint63)].
Local Definition dfa_10 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (7%uint63, 2%uint63); (10%uint63, 3%uint63); (11%uint63, 38%uint63); (7%uint63, 12%uint63); (7%uint63, 13%uint63); (6%uint63, 4%uint63); (6%uint63, 5%uint63); (7%uint63, 18%uint63); (7%uint63, 19%uint63); (6%uint63, 8%uint63); (6%uint63, 9%uint63); (10%uint63, 14%uint63); (10%uint63, 15%uint63); (24%uint63, 38%uint63); (25%uint63, 38%uint63); (26%uint63, 38%uint63); (27%uint63, 38%uint63); (10%uint63, 16%uint63); (10%uint63, 17%uint63); (7%uint63, 29%uint63); (7%uint63, 31%uint63); (7%uint63, 32%uint63); (7%uint63, 34%uint63); (6%uint63, 20%uint63); (6%uint63, 21%uint63); (6%uint63, 22%uint63); (6%uint63, 23%uint63); (35%uint63, 38%uint63); (10%uint63, 28%uint63); (36%uint63, 38%uint63); (10%uint63, 30%uint63); (10%uint63, 33%uint63); (36%uint63, 38%uint63); (10%uint63, 33%uint63); (6%uint63, 37%uint63); (6%uint63, 37%uint63); (7%uint63, 34%uint63); (43%uint63, 39%uint63); (44%uint63, 42%uint63); (7%uint63, 58%uint63); (7%uint63, 59%uint63); (60%uint63, 42%uint63); (6%uint63, 40%uint63); (6%uint63, 41%uint63); (7%uint63, 34%uint63); (49%uint63, 38%uint63); (50%uint63, 38%uint63); (50%uint63, 38%uint63); (6%uint63, 45%uint63); (6%uint63, 45%uint63); (7%uint63, 59%uint63); (7%uint63, 59%uint63); (7%uint63, 59%uint63); (60%uint63, 42%uint63); (60%uint63, 42%uint63); (60%uint63, 42%uint63); (60%uint63, 42%uint63); (10%uint63, 46%uint63); (10%uint63, 47%uint63); (6%uint63, 41%uint63); (6%uint63, 41%uint63); (6%uint63, 41%uint63); (6%uint63, 41%uint63)].
Local Definition dfa_11 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 2%uint63); (5%uint63, 6%uint63); (3%uint63, 8%uint63); (3%uint63, 9%uint63); (3%uint63, 11%uint63); (21%uint63, 7%uint63); (23%uint63, 13%uint63); (4%uint63, 10%uint63); (4%uint63, 12%uint63); (14%uint63, 57%uint63); (4%uint63, 15%uint63); (16%uint63, 59%uint63); (27%uint63, 19%uint63); (3%uint63, 18%uint63); (17%uint63, 61%uint63); (3%uint63, 20%uint63); (3%uint63, 25%uint63); (4%uint63, 22%uint63); (27%uint63, 28%uint63); (4%uint63, 24%uint63); (3%uint63, 34%uint63); (29%uint63, 61%uint63); (3%uint63, 35%uint63); (30%uint63, 61%uint63); (4%uint63, 26%uint63); (31%uint63, 61%uint63); (3%uint63, 47%uint63); (27%uint63, 45%uint63); (3%uint63, 50%uint63); (3%uint63, 51%uint63); (3%uint63, 51%uint63); (3%uint63, 56%uint63); (3%uint63, 63%uint63); (4%uint63, 37%uint63); (4%uint63, 41%uint63); (3%uint63, 63%uint63); (32%uint63, 61%uint63); (52%uint63, 19%uint63); (53%uint63, 19%uint63); (54%uint63, 19%uint63); (33%uint63, 61%uint63); (48%uint63, 61%uint63); (55%uint63, 19%uint63); (48%uint63, 61%uint63); (27%uint63, 45%uint63); (55%uint63, 19%uint63); (4%uint63, 49%uint63); (3%uint63, 51%uint63); (36%uint63, 61%uint63); (4%uint63, 26%uint63); (4%uint63, 26%uint63); (3%uint63, 47%uint63); (3%uint63, 47%uint63); (3%uint63, 47%uint63); (3%uint63, 47%uint63); (4%uint63, 42%uint63); (21%uint63, 58%uint63); (23%uint63, 38%uint63); (21%uint63, 60%uint63); (23%uint63, 39%uint63); (21%uint63, 62%uint63); (23%uint63, 40%uint63); (4%uint63, 44%uint63)].
Local Definition dfa_12 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (4%uint63, 3%uint63); (9%uint63, 7%uint63); (5%uint63, 39%uint63); (10%uint63, 47%uint63); (11%uint63, 47%uint63); (8%uint63, 48%uint63); (4%uint63, 6%uint63); (18%uint63, 47%uint63); (9%uint63, 13%uint63); (9%uint63, 15%uint63); (9%uint63, 17%uint63); (19%uint63, 48%uint63); (4%uint63, 12%uint63); (20%uint63, 48%uint63); (4%uint63, 14%uint63); (21%uint63, 48%uint63); (4%uint63, 16%uint63); (9%uint63, 23%uint63); (31%uint63, 47%uint63); (32%uint63, 47%uint63); (33%uint63, 47%uint63); (27%uint63, 48%uint63); (4%uint63, 22%uint63); (34%uint63, 48%uint63); (35%uint63, 48%uint63); (35%uint63, 48%uint63); (37%uint63, 47%uint63); (4%uint63, 24%uint63); (4%uint63, 25%uint63); (4%uint63, 26%uint63); (9%uint63, 28%uint63); (9%uint63, 29%uint63); (9%uint63, 30%uint63); (38%uint63, 47%uint63); (38%uint63, 47%uint63); (4%uint63, 26%uint63); (9%uint63, 36%uint63); (9%uint63, 36%uint63); (41%uint63, 40%uint63); (45%uint63, 42%uint63); (11%uint63, 47%uint63); (45%uint63, 56%uint63); (44%uint63, 48%uint63); (49%uint63, 47%uint63); (11%uint63, 47%uint63); (63%uint63, 42%uint63); (4%uint63, 43%uint63); (41%uint63, 46%uint63); (9%uint63, 23%uint63); (52%uint63, 48%uint63); (4%uint63, 26%uint63); (49%uint63, 47%uint63); (9%uint63, 51%uint63); (4%uint63, 61%uint63); (49%uint63, 47%uint63); (45%uint63, 56%uint63); (55%uint63, 48%uint63); (49%uint63, 47%uint63); (58%uint63, 48%uint63); (58%uint63, 48%uint63); (21%uint63, 48%uint63); (58%uint63, 48%uint63); (11%uint63, 47%uint63)].
Local Definition dfa_13 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (21%uint63, 30%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (12%uint63, 2%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (12%uint63, 3%uint63); (12%uint63, 4%uint63); (12%uint63, 6%uint63); (12%uint63, 7%uint63); (12%uint63, 8%uint63); (12%uint63, 9%uint63); (12%uint63, 10%uint63); (12%uint63, 11%uint63); (12%uint63, 11%uint63); (13%uint63, 2%uint63); (14%uint63, 2%uint63); (15%uint63, 2%uint63); (16%uint63, 2%uint63); (17%uint63, 2%uint63); (18%uint63, 2%uint63); (19%uint63, 2%uint63); (20%uint63, 2%uint63); (20%uint63, 2%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (12%uint63, 11%uint63); (12%uint63, 45%uint63); (12%uint63, 46%uint63); (12%uint63, 47%uint63); (12%uint63, 47%uint63); (12%uint63, 39%uint63); (12%uint63, 40%uint63); (12%uint63, 41%uint63); (12%uint63, 42%uint63); (12%uint63, 43%uint63); (12%uint63, 44%uint63); (12%uint63, 44%uint63); (53%uint63, 2%uint63); (54%uint63, 2%uint63); (55%uint63, 2%uint63); (56%uint63, 2%uint63)].
Local Definition dfa_14 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 2%uint63); (12%uint63, 3%uint63); (57%uint63, 8%uint63); (4%uint63, 6%uint63); (4%uint63, 7%uint63); (16%uint63, 9%uint63); (18%uint63, 11%uint63); (60%uint63, 22%uint63); (23%uint63, 13%uint63); (21%uint63, 17%uint63); (25%uint63, 14%uint63); (4%uint63, 10%uint63); (57%uint63, 28%uint63); (57%uint63, 31%uint63); (30%uint63, 24%uint63); (4%uint63, 34%uint63); (38%uint63, 20%uint63); (4%uint63, 35%uint63); (33%uint63, 27%uint63); (57%uint63, 41%uint63); (4%uint63, 39%uint63); (60%uint63, 37%uint63); (4%uint63, 15%uint63); (53%uint63, 29%uint63); (4%uint63, 19%uint63); (44%uint63, 36%uint63); (54%uint63, 32%uint63); (60%uint63, 22%uint63); (57%uint63, 46%uint63); (4%uint63, 45%uint63); (60%uint63, 22%uint63); (57%uint63, 51%uint63); (4%uint63, 47%uint63); (18%uint63, 63%uint63); (18%uint63, 63%uint63); (62%uint63, 42%uint63); (60%uint63, 52%uint63); (4%uint63, 26%uint63); (18%uint63, 63%uint63); (56%uint63, 48%uint63); (60%uint63, 22%uint63); (57%uint63, 59%uint63); (58%uint63, 50%uint63); (4%uint63, 61%uint63); (18%uint63, 63%uint63); (60%uint63, 22%uint63); (18%uint63, 63%uint63); (62%uint63, 55%uint63); (58%uint63, 50%uint63); (62%uint63, 55%uint63); (60%uint63, 22%uint63); (60%uint63, 52%uint63); (4%uint63, 40%uint63); (4%uint63, 43%uint63); (57%uint63, 59%uint63); (4%uint63, 61%uint63); (4%uint63, 10%uint63); (4%uint63, 61%uint63); (60%uint63, 22%uint63); (4%uint63, 10%uint63); (18%uint63, 63%uint63); (4%uint63, 49%uint63); (25%uint63, 14%uint63)].
Local Definition dfa_15 : ExplicitDFA.config_t := [(0%uint63, 2%uint63); (3%uint63, 11%uint63); (21%uint63, 30%uint63); (3%uint63, 12%uint63); (3%uint63, 13%uint63); (3%uint63, 15%uint63); (3%uint63, 16%uint63); (3%uint63, 17%uint63); (3%uint63, 18%uint63); (3%uint63, 19%uint63); (3%uint63, 20%uint63); (22%uint63, 30%uint63); (23%uint63, 30%uint63); (24%uint63, 30%uint63); (3%uint63, 20%uint63); (25%uint63, 30%uint63); (26%uint63, 30%uint63); (27%uint63, 30%uint63); (28%uint63, 30%uint63); (29%uint63, 30%uint63); (29%uint63, 30%uint63); (4%uint63, 11%uint63); (5%uint63, 11%uint63); (6%uint63, 11%uint63); (7%uint63, 11%uint63); (8%uint63, 11%uint63); (9%uint63, 11%uint63); (10%uint63, 11%uint63); (14%uint63, 11%uint63); (14%uint63, 11%uint63); (60%uint63, 31%uint63); (61%uint63, 32%uint63); (62%uint63, 33%uint63); (63%uint63, 34%uint63); (63%uint63, 35%uint63); (63%uint63, 36%uint63); (63%uint63, 37%uint63); (63%uint63, 38%uint63); (63%uint63, 38%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (24%uint63, 30%uint63); (27%uint63, 30%uint63); (27%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (24%uint63, 30%uint63); (3%uint63, 20%uint63); (3%uint63, 40%uint63); (3%uint63, 42%uint63); (3%uint63, 43%uint63); (3%uint63, 43%uint63); (3%uint63, 39%uint63); (3%uint63, 41%uint63); (3%uint63, 44%uint63); (3%uint63, 45%uint63); (3%uint63, 46%uint63); (3%uint63, 47%uint63); (3%uint63, 47%uint63); (53%uint63, 11%uint63); (54%uint63, 11%uint63); (55%uint63, 11%uint63); (56%uint63, 11%uint63)].

(* ngram_5 mir=True *)
Lemma nonhalt_027_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD1RA_1LE0RG_0LA0RE_0LC0LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD1LA_1RE0LG_0RA0LE_0RC0RB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD1RA_1LE0RG_0LA1RB_0LC0LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD1LA_1RE0LG_0RA1LB_0RC0RB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RF_1LE1LD_1LB0RG_---0RG_1RA1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RD0LF_1RE1RD_1RB0LG_---0LG_1LA1LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_03 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1LA_1LE0RG_0LF0LA_1RG1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1RA_1RE0LG_0RF0RA_1LG1RB_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1LA_1LE0RG_0RF0LA_1RG1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1RA_1RE0LG_0LF0RA_1LG1RB_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1LA_1LE0RG_1RC0LA_1RG1LB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1RA_1RE0LG_1LC0RA_1LG1RB_0LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_06 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RF_1LA---_1LF1LE_1LB0RG_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD0LF_1RA---_1RF1RE_1RB0LG_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_07 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RF_0LE---_1LF1LE_1LB0RG_1RA1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LF_0RE---_1RF1RE_1RB0LG_1LA1LF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_08 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LC1LD_0LF0LE_0RA0RG_1RG1LD_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RF_1RC1RD_0RF0RE_0LA0LG_1LG1RD_1LE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_09 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RF_1LE0RA_1LB0LA_1RG0LD_1RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LF_1RE0LA_1RB0RA_1LG0RD_1LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_10 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RB_1RE0RF_1RF---_1LG0RB_1LA1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0LB_1LE0LF_1LF---_1RG0LB_1RA1RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RC_1LA0RE_0RF---_1RG0LC_1LF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LC_1RA0LE_0LF---_1LG0RC_1RF0LD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1LA0RE_0RF1RG_1LB0LD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1RA0LE_0LF1LG_1RB0RD_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1LA0RE_0RF1RG_1LB0LD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1RA0LE_0LF1LG_1RB0RD_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1LA0RE_0RF1RG_1LB0LD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1RA0LE_0LF1LG_1RB0RD_1RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LB0LC_1RC1RA_1LG---_0LD1LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_1RB0RC_1LC1LA_1RG---_0RD1RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1LE0RG_0LF0LA_1LA0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1RE0LG_0RF0RA_1RA0RD_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RD_1RE1RG_1LF0RA_1RC0LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LD_1LE1LG_1RF0LA_1LC0RA_0RA---") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LD_1LB1LD_0LF0LG_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_0RE0RD_1RB1RD_0RF0RG_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LD_1LB1LD_0LF1LG_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_0RE0RD_1RB1RD_0RF1RG_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LD_1LB1LD_0LG0RE_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_0RE0RD_1RB1RD_0RG0LE_---0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LD_1LB1LD_0LG1RC_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_0RE0RD_1RB1RD_0RG1LC_---1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_22 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RD_1RE0RF_1LA0RE_1LA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LD_1LE0LF_1RA0LE_1RA1LG_0RA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RF_1RE0RD_1LA0RE_1LA1RG_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LF_1LE0LD_1RA0LE_1RA1LG_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RF_0LE1RG_0LA1LE_0RD0RB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LF_0RE1LG_0RA1RE_0LD0LB_---0LA") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_25 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_1RD0RE_0RA1LF_1LG0RA_1LA0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_1LD0LE_0LA1RF_1RG0LA_1RA0RB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_26 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RA_1RE1LE_1LD0RA_1LG---_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LA_1LE1RE_1RD0LA_1RG---_0RD0RE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_27 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1LC_1LE0RA_1RC---_0LG0LA_1LA0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1RC_1RE0LA_1LC---_0RG0RA_1RA0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_28 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RC_0LE1RC_1RF0LD_1RG---_0RA0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LC_0RE1LC_1LF0RD_1LG---_0LA0LG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_29 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1LF_1LA0RE_1LB---_1LB0LC_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1RF_1RA0LE_1RB---_1RB0RC_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_30 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1LF_1LA1RE_1LF---_1LB0LC_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1RF_1RA1LE_1RF---_1RB0RC_0LA0LD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_31 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LD_1LE0RB_0LA1RA_1LA0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RD_1RE0LB_0RA1LA_1RA0RD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_32 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LD_1LE0RB_0LA1RE_1LA0LD_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RD_1RE0LB_0RA1LE_1RA0RD_1LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_33 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RA_1LD0RE_0LA0LE_1LE1LB_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LA_1RD0LE_0RA0RE_1RE1RB_---0LA") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_34 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_1LE0RA_0LA0LC_1LA0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LE_1RE0LA_0RA0RC_1RA0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_35 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_1LE0RA_0LA1LE_1LA0LD_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LE_1RE0LA_0RA1RE_1RA0RD_0RB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_36 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_0RC0LE_0RA1LF_0LD0LA_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LE_0LC0RE_0LA1RF_0RD0RA_0LD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_37 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RF_1LA1LE_1RA1RF_0LB0LD_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LF_1RA1RE_1LA1LF_0RB0RD_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_38 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LE_1LC1RF_1RF1LA_0RB0RE_0LD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RE_1RC1LF_1LF1RA_0LB0LE_0RD---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_39 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RC_1RE0RC_1LF0RA_0LD0LA_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LC_1LE0LC_1RF0LA_0RD0RA_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_40 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RA_0LE1RF_1LA0LA_1LE0RG_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LA_0RE1LF_1RA0RA_1RE0LG_0LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_41 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LE_1LA0LE_1RG1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RE_1RA0RE_1LG1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_42 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC0RG_1RF1LA_0RB0RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC0LG_1LF1RA_0LB0LE_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_43 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_0LF1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_0RF1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_44 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_0RD1LA_0RB0RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_0LD1RA_0LB0LG_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_45 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_0RD1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_0LD1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_46 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_1LC1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_1RC1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_47 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_1RC1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_1LC1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_48 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_1RF1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_1LF1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_49 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RF_1RG1LA_0RB0RG_1RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LF_1LG1RA_0LB0LG_1LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_50 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LC1RG_1RF1LA_0RB0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RC1LG_1LF1RA_0LB0LE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_51 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LE0RG_1RF1LA_0RB0RE_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RE0LG_1LF1RA_0LB0LE_0RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_52 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD0LE_1LE1RG_1RF1LA_0RB0RE_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD0RE_1RE1LG_1LF1RA_0LB0LE_0LB---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_53 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RA_0LE0RG_1RD1LF_1LE1LB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0LA_0RE0LG_1LD1RF_1RE1RB_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_54 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RA_0LE0RG_1RD1LF_1LE1LB_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD0LA_0RE0LG_1LD1RF_1RE1RB_---1LB") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_55 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RG_1RE---_1LA0LA_1LE1LB_0RA1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LG_1LE---_1RA0RA_1RE1RB_0LA1LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_56 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RA_1RE1LF_1LD---_1LA0LC_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LA_1LE1RF_1RD---_1RA0RC_0LA1LG") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_57 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1LF_1LE0LA_---1RA_1RG1LC_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD1RF_1RE0RA_---1LA_1LG1RC_0LG1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_58 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RA_1RF1RE_1LF---_1RD0LG_0LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0LA_1LF1LE_1RF---_1LD0RG_0RF0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_59 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RB_1LE1RG_1LB0LC_---1LE_1RC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LB_1RE1LG_1RB0RC_---1RE_1LC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_60 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1LE0RA_0LA0LD_1LA0LD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1RE0LA_0RA0RD_1RA0RD_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_61 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RA_1RE0RA_1LF---_0LD0LG_1LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LA_1LE0LA_1RF---_0RD0RG_1RA0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_62 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_0LE1RG_0RC1LE_1LC1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LB_0RE1LG_0LC1RE_1RC1RA_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_63 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_1LE1RG_0RC1LE_1LC1LA_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LB_1RE1LG_0LC1RE_1RC1RA_0RA---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_64 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1LC_1LE0RB_0RG1LA_1RE1LF_---0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1RC_1RE0LB_0LG1RA_1LE1RF_---0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_65 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1LF_1LE0LA_---1RA_1RG1LC_0RG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1RF_1RE0RA_---1LA_1LG1RC_0LG1LE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_66 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RB_0RE1RG_1LE1LF_0RB0LA_---1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LB_0LE1LG_1RE1RF_0LB0RA_---1RF") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_67 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_1LE0RA_1LA1LG_0LG1LG_1RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD---_1RE0LA_1RA1RG_0RG1RG_1LE0RD") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_68 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_1RA1LE_0RF0LC_0LG1RD_---1RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_1LA1RE_0LF0RC_0RG1LD_---1LB") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_69 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RG_1RA1LE_0RF0LC_---1RD_1RB0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LG_1LA1RE_0LF0RC_---1LD_1LB0RB") dfa_8 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_70 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD---_1LE0RA_0LG1LA_1RC1LE_0LA0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD---_1RE0LA_0RG1RA_1LC1RE_0RA0LC") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_71 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1RG_1RE0LE_1LA0RB_0RE0LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD1LG_1LE0RE_1RA0LB_0LE0RD_0LD---") dfa_9 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_72 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1RG_1RE0LE_1LA0RB_1RD0LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD1LG_1LE0RE_1RA0LB_1LD0RD_0LD---") dfa_10 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_73 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RE_1LA0LE_1RA0LF_1RG0LC_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LE_1RA0RE_1LA0RF_1LG0RC_1LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_74 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LD_0LE0RA_1RA1LD_1LC1RG_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0RD_0RE0LA_1LA1RD_1RC1LG_1RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_75 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RE_1LA0LC_1RD1RB_1LC1LE_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0LE_1RA0RC_1LD1LB_1RC1RE_0LC---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_76 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RE_1LA1LE_0LA0RA_1LC0RC_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0LE_1RA1RE_0RA0LA_1RC0LC_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_77 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RE_1LA1LE_0LA0RA_1LC1LA_0RF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0LE_1RA1RE_0RA0LA_1RC1RA_0LF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_78 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LD_1LE0RA_0LA0LE_1LA0LD_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RD_1RE0LA_0RA0RE_1RA0RD_0LE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_79 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1RE1LF_1LD---_1LA0LC_0RA1RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_1LE1RF_1RD---_1RA0RC_0LA1LG") dfa_11 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_80 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA0LC_1LA0LD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LE_1RE0LA_0RA0RC_1RA0RD_0RE---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_81 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA0LC_1LA0LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LE_1RE0LA_0RA0RC_1RA0RD_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_82 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA0LE_0RD0LD_1LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LE_1RE0LA_0RA0RE_0LD0RD_1RA---") dfa_12 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_83 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA1LE_1LA0LD_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LE_1RE0LA_0RA1RE_1RA0RD_0LD---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_84 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE0RA_0LA0LB_0LA0LD_0LF---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE0LA_0RA0RB_0RA0RD_0RF---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_85 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0LB0LE_1LA0RB_0LD0RD_1RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0RB0RE_1RA0LB_0RD0LD_1LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_86 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RE_1LG0LC_0RF1RA_---1RC_1RC1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LE_1RG0RC_0LF1LA_---1LC_1LC1LA") dfa_13 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_87 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1LA_1RF0LE_1RA0LC_0LD0RD_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1RA_1LF0RE_1LA0RC_0RD0LD_0LC---") dfa_14 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_027_88 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD1RA_1LE0RF_1LC0LD_0RG1RA_---1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD1LA_1RE0LF_1RC0RD_0LG1LA_---1LD") dfa_15 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_89 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0LD_1RE0LA_0RF1RB_1RG0RF_1RC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC---_1RD0RD_1LE0RA_0LF1LB_1LG0LF_1LC0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_90 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0RD_1RE1RA_1LF0RF_0RD0LB_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC---_1RD0LD_1LE1LA_1RF0LF_0LD0RB_0RC1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_91 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0RD_1RE1RA_1LF0RF_0RD0LG_0LC1LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC---_1RD0LD_1LE1LA_1RF0LF_0LD0RG_0RC1RG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_92 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA0RD_1RE---_1RF1LG_0RB1RC_0LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC0LA_1RA0LD_1LE---_1LF1RG_0LB1LC_0RA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_93 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LD0RC_1LA1LC_---0RF_1RD0RG_0RB0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RD0LC_1RA1RC_---0LF_1LD0LG_0LB0RG") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_94 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1RD_1LE---_1LA0LE_0RB1RC_1LE0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LA1LD_1RE---_1RA0RE_0LB1LC_1RE0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_95 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1RD_1LE---_1LA0LE_0RB1RC_1RC0LB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LA1LD_1RE---_1RA0RE_0LB1LC_1LC0RB") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_96 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RD0RC_1RE1LF_1RF1RA_1LD0LF_---1RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC0LG_0LD0LC_1LE1RF_1LF1LA_1RD0RF_---1LC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_027_97 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LE0RD_0RE---_1RF0RG_1LA0RC_1LF0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LB_0RE0LD_0LE---_1LF0LG_1RA0LC_1RF0RC") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_027_98 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1LD_1RE0RB_1LF1RA_0LA0LA_1LA0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LD_---1RD_1LE0LB_1RF1LA_0RA0RA_1RA0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_027_99 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_1RE0RB_0RF0RA_1LG0LE_1LA1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RG_0RC1LD_---1LD_1LE0LB_0LF0LA_1RG0RE_1RA1RF") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
