(* RRBA7_490.v — 5 machine-checked BB(7) RRBA proofs (shard 490) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_490_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LB_1LF0LA_0LA0RB_1LA0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_490_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RF_1RF0LB_0RD---_0LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_490_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LE0LD_1RA1LD_0RG0RA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_490_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA0RE_1RG1RF_1RC1LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_490_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB0LE_0LF1LG_0RA---_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
