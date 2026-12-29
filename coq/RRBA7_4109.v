(* RRBA7_4109.v — 5 machine-checked BB(7) RRBA proofs (shard 4109) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4109_00 : ~halts (TM_from_str "1RB1LD_0RC1LD_0RD0RF_0LE1LB_1LF0LG_0LA0RF_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4109_01 : ~halts (TM_from_str "1RB1LE_0LC1LC_1LD1LB_1RE1LG_1RB0RF_1RA1RE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4109_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0LD_0LA1RD_0RG0RE_1RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4109_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1RC_1RF0RA_0LC---_0LA0RA_0RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4109_04 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0LE_0LF0RC_1LD1RF_1RG0RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
