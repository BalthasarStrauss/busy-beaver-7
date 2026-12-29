(* RRBA7_4105.v — 5 machine-checked BB(7) RRBA proofs (shard 4105) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4105_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LE1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4105_01 : ~halts (TM_from_str "1RB0RG_0LC1RF_0RD1LB_0LE1RA_1RD1LC_0RE0RB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4105_02 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RA0RE_1RF---_0RC1RG_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4105_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1LE0RF_1RB0LG_0RB0RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4105_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LE_1LF1LB_0LB1LF_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
