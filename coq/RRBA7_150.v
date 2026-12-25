(* RRBA7_150.v — 5 machine-checked BB(7) RRBA proofs (shard 150) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_150_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LB_1LA0LC_0RA0RB_0RE0RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_150_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1RE0RA_1LC1LF_0RA1RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_150_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RA_1LA1RD_1LD1LF_0LG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_150_03 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA1LD_1LC1LE_1RF0LC_1LB0RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_150_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_0LC1LE_0LF0RB_1RB0LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
