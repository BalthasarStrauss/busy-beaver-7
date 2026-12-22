(* FAR7_006.v — 100 machine-checked BB(7) NONHALT_FAR proofs (shard 6/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 4%uint63); (2%uint63, 5%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (16%uint63, 21%uint63); (17%uint63, 21%uint63); (2%uint63, 10%uint63); (2%uint63, 11%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (36%uint63, 22%uint63); (38%uint63, 23%uint63); (39%uint63, 24%uint63); (40%uint63, 25%uint63); (41%uint63, 26%uint63); (42%uint63, 27%uint63); (43%uint63, 28%uint63); (44%uint63, 29%uint63); (44%uint63, 29%uint63); (2%uint63, 46%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 51%uint63); (2%uint63, 51%uint63); (2%uint63, 52%uint63); (20%uint63, 21%uint63); (2%uint63, 60%uint63); (2%uint63, 61%uint63); (2%uint63, 62%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 37%uint63); (53%uint63, 21%uint63); (2%uint63, 37%uint63); (54%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (58%uint63, 21%uint63); (30%uint63, 21%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (45%uint63, 21%uint63); (2%uint63, 59%uint63); (47%uint63, 21%uint63); (2%uint63, 59%uint63); (47%uint63, 21%uint63); (31%uint63, 21%uint63); (32%uint63, 21%uint63); (33%uint63, 21%uint63); (34%uint63, 21%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (5%uint63, 21%uint63); (6%uint63, 21%uint63); (7%uint63, 21%uint63); (4%uint63, 2%uint63); (4%uint63, 3%uint63); (4%uint63, 8%uint63); (4%uint63, 9%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (4%uint63, 12%uint63); (4%uint63, 13%uint63); (14%uint63, 21%uint63); (15%uint63, 21%uint63); (4%uint63, 16%uint63); (4%uint63, 17%uint63); (18%uint63, 21%uint63); (20%uint63, 21%uint63); (4%uint63, 19%uint63); (20%uint63, 21%uint63); (4%uint63, 19%uint63); (51%uint63, 22%uint63); (52%uint63, 23%uint63); (53%uint63, 24%uint63); (55%uint63, 25%uint63); (57%uint63, 26%uint63); (63%uint63, 27%uint63); (63%uint63, 28%uint63); (63%uint63, 29%uint63); (63%uint63, 29%uint63); (4%uint63, 31%uint63); (46%uint63, 21%uint63); (4%uint63, 35%uint63); (4%uint63, 36%uint63); (4%uint63, 36%uint63); (48%uint63, 21%uint63); (48%uint63, 21%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (59%uint63, 21%uint63); (60%uint63, 21%uint63); (61%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (30%uint63, 21%uint63); (32%uint63, 21%uint63); (4%uint63, 54%uint63); (33%uint63, 21%uint63); (4%uint63, 54%uint63); (34%uint63, 21%uint63); (34%uint63, 21%uint63); (4%uint63, 37%uint63); (4%uint63, 38%uint63); (4%uint63, 39%uint63); (20%uint63, 21%uint63); (4%uint63, 40%uint63); (4%uint63, 44%uint63); (4%uint63, 41%uint63); (4%uint63, 45%uint63); (4%uint63, 47%uint63); (4%uint63, 49%uint63); (4%uint63, 50%uint63); (4%uint63, 50%uint63); (4%uint63, 42%uint63)].
Local Definition dfa_3 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_4 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63)].
Local Definition dfa_5 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 3%uint63); (14%uint63, 4%uint63); (15%uint63, 5%uint63); (16%uint63, 6%uint63); (17%uint63, 7%uint63); (18%uint63, 8%uint63); (19%uint63, 9%uint63); (20%uint63, 10%uint63); (20%uint63, 10%uint63); (42%uint63, 47%uint63); (43%uint63, 47%uint63); (44%uint63, 47%uint63); (45%uint63, 47%uint63); (46%uint63, 47%uint63); (48%uint63, 47%uint63); (54%uint63, 47%uint63); (56%uint63, 47%uint63); (56%uint63, 47%uint63); (56%uint63, 47%uint63); (14%uint63, 49%uint63); (13%uint63, 21%uint63); (20%uint63, 10%uint63); (18%uint63, 40%uint63); (14%uint63, 57%uint63); (14%uint63, 59%uint63); (14%uint63, 61%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (14%uint63, 63%uint63); (18%uint63, 55%uint63); (18%uint63, 55%uint63); (17%uint63, 24%uint63); (16%uint63, 33%uint63); (13%uint63, 25%uint63); (13%uint63, 26%uint63); (13%uint63, 27%uint63); (13%uint63, 28%uint63); (13%uint63, 29%uint63); (19%uint63, 23%uint63); (13%uint63, 30%uint63); (42%uint63, 58%uint63); (42%uint63, 60%uint63); (42%uint63, 62%uint63); (42%uint63, 62%uint63); (42%uint63, 62%uint63); (12%uint63, 22%uint63); (42%uint63, 62%uint63); (15%uint63, 34%uint63); (17%uint63, 31%uint63); (17%uint63, 32%uint63); (17%uint63, 32%uint63); (13%uint63, 30%uint63); (42%uint63, 62%uint63); (19%uint63, 23%uint63); (42%uint63, 62%uint63); (15%uint63, 34%uint63); (12%uint63, 35%uint63); (15%uint63, 34%uint63); (12%uint63, 36%uint63); (15%uint63, 34%uint63); (12%uint63, 37%uint63); (15%uint63, 34%uint63)].
Local Definition dfa_6 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (12%uint63, 2%uint63); (13%uint63, 30%uint63); (14%uint63, 31%uint63); (15%uint63, 32%uint63); (16%uint63, 33%uint63); (17%uint63, 34%uint63); (18%uint63, 35%uint63); (19%uint63, 36%uint63); (20%uint63, 37%uint63); (20%uint63, 37%uint63); (11%uint63, 21%uint63); (11%uint63, 22%uint63); (11%uint63, 23%uint63); (11%uint63, 24%uint63); (11%uint63, 25%uint63); (11%uint63, 26%uint63); (11%uint63, 27%uint63); (11%uint63, 28%uint63); (11%uint63, 29%uint63); (11%uint63, 29%uint63); (54%uint63, 3%uint63); (55%uint63, 4%uint63); (56%uint63, 5%uint63); (57%uint63, 6%uint63); (58%uint63, 7%uint63); (59%uint63, 8%uint63); (60%uint63, 9%uint63); (61%uint63, 10%uint63); (61%uint63, 10%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (13%uint63, 30%uint63); (62%uint63, 35%uint63); (63%uint63, 35%uint63); (63%uint63, 35%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (15%uint63, 32%uint63); (55%uint63, 41%uint63); (55%uint63, 42%uint63); (55%uint63, 43%uint63); (55%uint63, 44%uint63); (55%uint63, 45%uint63); (55%uint63, 46%uint63); (55%uint63, 46%uint63); (11%uint63, 47%uint63); (11%uint63, 48%uint63); (11%uint63, 49%uint63); (11%uint63, 50%uint63); (11%uint63, 51%uint63); (11%uint63, 52%uint63); (11%uint63, 53%uint63); (11%uint63, 53%uint63); (11%uint63, 28%uint63); (11%uint63, 28%uint63)].
Local Definition dfa_7 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (15%uint63, 2%uint63); (16%uint63, 30%uint63); (20%uint63, 31%uint63); (21%uint63, 32%uint63); (22%uint63, 33%uint63); (26%uint63, 34%uint63); (27%uint63, 35%uint63); (28%uint63, 36%uint63); (29%uint63, 37%uint63); (29%uint63, 37%uint63); (15%uint63, 3%uint63); (15%uint63, 4%uint63); (15%uint63, 5%uint63); (14%uint63, 11%uint63); (14%uint63, 12%uint63); (14%uint63, 13%uint63); (15%uint63, 6%uint63); (15%uint63, 7%uint63); (15%uint63, 8%uint63); (14%uint63, 17%uint63); (14%uint63, 18%uint63); (14%uint63, 19%uint63); (15%uint63, 9%uint63); (15%uint63, 10%uint63); (15%uint63, 10%uint63); (14%uint63, 23%uint63); (14%uint63, 24%uint63); (14%uint63, 25%uint63); (14%uint63, 25%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (48%uint63, 38%uint63); (51%uint63, 39%uint63); (53%uint63, 40%uint63); (55%uint63, 41%uint63); (57%uint63, 42%uint63); (59%uint63, 43%uint63); (59%uint63, 44%uint63); (59%uint63, 44%uint63); (28%uint63, 36%uint63); (28%uint63, 36%uint63); (50%uint63, 33%uint63); (14%uint63, 61%uint63); (52%uint63, 33%uint63); (14%uint63, 19%uint63); (14%uint63, 63%uint63); (14%uint63, 19%uint63); (14%uint63, 63%uint63); (14%uint63, 19%uint63); (14%uint63, 63%uint63); (54%uint63, 33%uint63); (14%uint63, 63%uint63); (62%uint63, 33%uint63); (14%uint63, 63%uint63); (62%uint63, 33%uint63); (15%uint63, 47%uint63); (14%uint63, 19%uint63); (15%uint63, 49%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_006_00 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LC_1RG1LF_1RD0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RC_1LG1RF_1LD0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_01 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_02 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RF_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_03 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1LG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1RG_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_04 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RA_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LA_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_05 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RB_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LB_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_06 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RC_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LC_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_07 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RD_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LD_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_09 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LF_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_10 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LC1RG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RC1LG_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_11 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LD0LE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RD0RE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LD0RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RD0LE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_13 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0LB_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0RB_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_14 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0LE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0RE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_006_15 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0LG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0RG_1LG1RF_0RE0RG_0LB0LE") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_16 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0RD_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0LD_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_17 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0LE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_18 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0RF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0LF_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_19 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE0RG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE0LG_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_20 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LC_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RC_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_21 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LC_1RG1LF_0RD0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RC_1LG1RF_0LD0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_22 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LC_1RG1LF_1RD0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RC_1LG1RF_1LD0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_23 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_24 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RF_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_25 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1LG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1RG_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_26 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RA_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LA_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_27 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RB_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LB_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_28 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RC_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LC_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_29 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RE_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LE_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_30 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RF_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LF_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_31 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LE1RG_1RG1LF_0LE0LG_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1RE1LG_1LG1RF_0RE0RG_0LB0LE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_32 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0LB_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0RB_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_006_33 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0LE_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0RE_0LB0LF_1LE1RG_0RF0RE") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_34 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0LF_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0RF_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_35 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0RE_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0LE_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_36 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0RF_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0LF_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_37 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE0RG_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE0LG_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_38 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LC_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RC_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_39 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LC_0RB0RF_1RE1LG_0RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RC_0LB0LF_1LE1RG_0LD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_40 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LC_0RB0RF_1RE1LG_1RD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RC_0LB0LF_1LE1RG_1LD0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_41 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LE_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RE_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_42 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LF_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RF_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_43 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1LG_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1RG_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_44 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RA_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LA_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_45 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RB_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LB_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_46 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RC_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LC_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_47 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RD_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LD_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_48 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RE_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LE_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_49 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RF_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LF_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_50 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1LE1RG_0RB0RF_1RE1LG_0LF0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1RE1LG_0LB0LF_1LE1RG_0RF0RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_51 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_1LD1LE_0LG0LF_0RB0RG_1RF1LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_1RD1RE_0RG0RF_0LB0LG_1LF1RE") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_52 : ~halts (TM_from_str "1RB---_1RC1RB_0RD1LG_1RE0RA_1LF0LG_0LB0RC_0LE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LB_0LD1RG_1LE0LA_1RF0RG_0RB0LC_0RE0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_53 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_0LG0LE_1RA1RF_1LG1LF_0RE0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_0RG0RE_1LA1LF_1RG1RF_0LE0RD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_54 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RE_1LE0RB_1RA0LF_0LE0LG_1LG0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LB_1LD0LE_1RE0LB_1LA0RF_0RE0RG_1RG0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_55 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RF_1LE0RG_0LF1LE_0LG1RF_1RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LB_1LD0LF_1RE0LG_0RF1RE_0RG1LF_1LA0RD") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_56 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RB_1RE1RF_1LF0RA_0LC0LG_0LF1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LB_1LE1LF_1RF0LA_0RC0RG_0RF1RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_57 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0LG_1LE0LF_0RC0LF_0LG0LD_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LD_0RB0RG_1RE0RF_0LC0RF_0RG0RD_1LG0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_58 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0RF_1RB0RE_1LC0RA_0LG0LF_1LD1LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LD_0RD0LF_1LB0LE_1RC0LA_0RG0RF_1RD1RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_59 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RA_1LF0RE_0LD0RB_0LC0LG_0LD0LE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LD_1RB1LA_1RF0LE_0RD0LB_0RC0RG_0RD0RE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_60 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LF_1RG1LE_0LC0RB_1LE0RD_1RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RF_1LG1RE_0RC0LB_1RE0LD_1LB0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_61 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RF_1LB0LD_1LC1LE_0RA1RG_1LB0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LF_1RB0RD_1RC1RE_0LA1LG_1RB0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_62 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RF_1LB0LD_1LC1LE_0RA1RG_1LE0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LF_1RB0RD_1RC1RE_0LA1LG_1RE0LB") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_006_63 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RF_1LE0RA_1RB0LF_1LG1LE_1RG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LF_1RE0LA_1LB0RF_1RG1RE_1LG0LD") dfa_5 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_64 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LF_1LE1LB_0RC0LC_1LG0RA_1RD0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RF_1RE1RB_0LC0RC_1RG0LA_1LD0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_65 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_0RF0LE_0LG0LD_0LC0LE_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_0LF0RE_0RG0RD_0RC0RE_1LG0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_66 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_0RF0LE_1RF0LD_0LC0LE_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_0LF0RE_1LF0RD_0RC0RE_1LG0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_67 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1LE0LC_1RB0LB_0LE1RG_1RD0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1RE0RC_1LB0RB_0RE1LG_1LD0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_68 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_0LG1LE_1LB0RF_0LC1LC_1RA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_0RG1RE_1RB0LF_0RC1RC_1LA0RF") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_006_69 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RF0LE_1LG0LC_1RG0RA_0LF0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LF0RE_1RG0RC_1LG0LA_0RF0LD") dfa_6 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_70 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LE_0LE1RD_1RF0RA_1LG0LC_1RE0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RE_0RE1LD_1LF0LA_1RG0RC_1LE0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_71 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_0RB0LE_1RF0LF_1RD1LC_0RF1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_0LB0RE_1LF0RF_1LD1RC_0LF1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_72 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RF1LE_0LD0LF_0RB0RD_0LG1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LF1RE_0RD0RF_0LB0LD_0RG1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_73 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RF1LE_0LD0LF_0RB0RD_1RB1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LF1RE_0RD0RF_0LB0LD_1LB1LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_74 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LF0LE_0LD0RC_1LB0RB_0RA0LD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_0RF0RE_0RD0LC_1RB0LB_0LA0RD") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_75 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LF1LE_1LB1LD_1RA0LG_0LC1LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_0RF1RE_1RB1RD_1LA0RG_0RC1RC") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_76 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RB0LE_0RA1LF_0LD0LB_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LB0RE_0LA1RF_0RD0RB_1LF0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_77 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RB0LE_0RD1LF_0LD0LB_1RF0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LB0RE_0LD1RF_0RD0RB_1LF0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_78 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE1LG_1LC0RE_1LE1LF_1RA0LG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE1RG_1RC0LE_1RE1RF_1LA0RG") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_006_79 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RD_1LE0LG_0RE0LF_1RA0LD_0RB0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LD_1RE0RG_0LE0RF_1LA0RD_0LB0LA") dfa_7 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_80 : ~halts (TM_from_str "1RB0LA_0LB1RC_1RD---_0RE0LG_1RF1RE_1RG0RB_1LD1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RB1LC_1LD---_0LE0RG_1LF1LE_1LG0LB_1RD1RA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_81 : ~halts (TM_from_str "1RB0LA_0LC0LE_0LD0RD_1LE0RA_1RF1LC_---0RG_1RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0RE_0RD0LD_1RE0LA_1LF1RC_---0LG_1LD0LE") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_82 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RE1RD_1LE---_0RG0LF_0LB0LA_1RG0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LE1LD_1RE---_0LG0RF_0RB0RA_1LG0LA") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_83 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LD1LC_1LE1RF_1LA0RE_---1RG_1RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LD_1RD1RC_1RE1LF_1RA0LE_---1LG_1LE0LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_84 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LA1LD_1RB0LF_0RF1RG_1LC0RA_0RC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LE_0RA1RD_1LB0RF_0LF1LG_1RC0LA_0LC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_85 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LA1LD_1RB0LF_0RF1RG_1LC0RA_1RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LE_0RA1RD_1LB0RF_0LF1LG_1RC0LA_1LB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_86 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_1LA1LB_1RF0RE_1RD0RG_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA0RD_1RA1RB_1LF0LE_1LD0LG_0LA---") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_87 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LA1LD_0RE0LG_---1LA_0RG1RD_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LF_0RA1RD_0LE0RG_---1RA_0LG1LD_1RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_88 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LA1LD_1RE0LG_---0RF_0RG1RD_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LF_0RA1RD_1LE0RG_---0LF_0LG1LD_1RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_89 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LA1LD_1RD1LE_1LD0LB_0RG---_1RE0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RA1RD_1LD1RE_1RD0RB_0LG---_1LE0LA") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_90 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD1LC_1LE1RA_1LA0RF_---1RG_0RD0RG") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RD1RC_1RE1LA_1RA0LF_---1LG_0LD0LG") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_91 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RE1LD_0RE0LG_---1LA_0RG1RD_1LC0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LE1RD_0LE0RG_---1RA_0LG1LD_1RC0LA") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_92 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LB1LD_1LE1RA_1RF0LF_1LA0RB_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LG_0RB1RD_1RE1LA_1LF0RF_1RA0LB_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_93 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RE1LD_0LC0LF_1RF1RA_1LA0RE_0RD---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LG_1LE1RD_0RC0RF_1LF1LA_1RA0LE_0LD---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_5 mir=True *)
Lemma nonhalt_006_94 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1LD_1LE1LC_1RF0RA_---0RB_1LG1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC0LG_1LG1RD_1RE1RC_1LF0LA_---0LB_1RG1LE") dfa_4 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_95 : ~halts (TM_from_str "1RB0LA_0LC1RC_---1LD_0RE1LG_0RF1RD_1RA1RE_1LA0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LC_---1RD_0LE1RG_0LF1LD_1LA1LE_1RA0RF") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_96 : ~halts (TM_from_str "1RB0LA_0LC1RC_1LF1RD_1LE0RG_1LB0RE_1LA1LD_---0RB") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LC_1RF1LD_1RE0LG_1RB0LE_1RA1RD_---0LB") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_97 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1LD_1LC1LF_---0RF_0RC0RG_1RA1RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA1RD_1RC1RF_---0LF_0LC0LG_1LA1LD") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_006_98 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA1LD_1LE0LF_1RC0RA_0RB0RG_0RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA1RD_1RE0RF_1LC0LA_0LB0LG_0LE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_006_99 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1RC_1LF0LE_1LA0RF_1RG1RE_---0RC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1LC_1RF0RE_1RA0LF_1LG1LE_---0LC") dfa_3 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
