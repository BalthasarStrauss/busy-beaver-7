(* RRBA7_4167.v — 5 machine-checked BB(7) RRBA proofs (shard 4167) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4167_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1LD_1RA0LE_0RB1LD_0RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4167_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG---_1LE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4167_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LF0LD_0LE1LC_0RB1LC_0RE1LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4167_03 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LB_0LE1RF_1LB0RC_0RE0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4167_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE1LD_0LC1LF_1RA1LG_1RB0RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
