(* RRBA7_4115.v — 5 machine-checked BB(7) RRBA proofs (shard 4115) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4115_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RB_1RE1RA_1LE1LF_1LC1LB_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4115_01 : ~halts (TM_from_str "1RB---_0LC0LB_1LE1LD_1LB1RE_1LF0RG_0RG0LA_0RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4115_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1LC_1RE1LB_1RF0RG_1RA0LC_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4115_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1LF_1LB0LG_1LG1RC_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4115_04 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_1LE0RF_1LB1LE_0LE0LA_1RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
