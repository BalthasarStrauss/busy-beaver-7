(* FAR7_078.v — 9 machine-checked BB(7) NONHALT_FAR proofs (shard 78/78) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63)].
Local Definition dfa_2 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (3%uint63, 21%uint63); (2%uint63, 6%uint63); (2%uint63, 7%uint63); (2%uint63, 8%uint63); (2%uint63, 9%uint63); (4%uint63, 21%uint63); (5%uint63, 21%uint63); (10%uint63, 21%uint63); (11%uint63, 21%uint63); (2%uint63, 14%uint63); (2%uint63, 15%uint63); (2%uint63, 16%uint63); (2%uint63, 17%uint63); (12%uint63, 21%uint63); (13%uint63, 21%uint63); (19%uint63, 21%uint63); (20%uint63, 21%uint63); (20%uint63, 21%uint63); (2%uint63, 18%uint63); (2%uint63, 18%uint63); (30%uint63, 22%uint63); (31%uint63, 23%uint63); (32%uint63, 24%uint63); (33%uint63, 25%uint63); (34%uint63, 26%uint63); (35%uint63, 27%uint63); (36%uint63, 28%uint63); (37%uint63, 29%uint63); (37%uint63, 29%uint63); (2%uint63, 55%uint63); (2%uint63, 57%uint63); (2%uint63, 59%uint63); (2%uint63, 61%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 63%uint63); (2%uint63, 53%uint63); (2%uint63, 53%uint63); (2%uint63, 46%uint63); (2%uint63, 47%uint63); (2%uint63, 48%uint63); (2%uint63, 49%uint63); (2%uint63, 50%uint63); (2%uint63, 50%uint63); (56%uint63, 21%uint63); (58%uint63, 21%uint63); (60%uint63, 21%uint63); (62%uint63, 21%uint63); (62%uint63, 21%uint63); (38%uint63, 21%uint63); (39%uint63, 21%uint63); (20%uint63, 21%uint63); (39%uint63, 21%uint63); (40%uint63, 21%uint63); (2%uint63, 51%uint63); (41%uint63, 21%uint63); (2%uint63, 52%uint63); (42%uint63, 21%uint63); (2%uint63, 54%uint63); (43%uint63, 21%uint63); (2%uint63, 54%uint63); (44%uint63, 21%uint63)].

(* ngram_6 mir=True *)
Lemma nonhalt_078_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_0RA0LE_0LC0LF_1LE0LE_0LB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LA_0LA0RE_0RC0RF_1RE0RE_0RB---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_078_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_0RA0LE_0LC0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LA_0LA0RE_0RC0RF_1RE0RE_0LA---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_078_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0LF_1RA1LE_0LC0RB_1LE0RD_0LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0RF_1LA1RE_0RC0LB_1RE0LD_0RE---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_078_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RA_1RB0LE_1RG0LC_0RB1RB_1LE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LA_1LB0RE_1LG0RC_0LB1LB_1RE---") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_4 mir=True *)
Lemma nonhalt_078_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RC_0LF0LE_1LC1LE_1RA1LA_---0LF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LC_0RF0RE_1RC1RE_1LA1RA_---0RF") dfa_1 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_078_05 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0RB_1LE0RD_1LA1LE_1RA0LF_---0LC") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD0LB_1RE0LD_1RA1RE_1LA0RF_---0RC") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_078_06 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0RD_0LE0RA_1LC0LF_1LE0LF_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD0LD_0RE0LA_1RC0RF_1RE0RF_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_6 mir=True *)
Lemma nonhalt_078_07 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0RD_0LE0RA_1LC0LF_1LE1RD_0LC---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD0LD_0RE0LA_1RC0RF_1RE1LD_0RC---") dfa_0 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* trace_suf_w2000_n64 mir=True *)
Lemma nonhalt_078_08 : ~halts (TM_from_str "1RB1RG_1RC1RG_0RD0RF_1RE0LE_1LD1LC_0LA1LF_0RB---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LG_0LD0LF_1LE0RE_1RD1RC_0RA1RF_0LB---") dfa_2 524288%N 8000000%N 2000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
