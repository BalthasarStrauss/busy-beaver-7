(* RRBA7_4073.v — 5 machine-checked BB(7) RRBA proofs (shard 4073) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4073_00 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LD0RG_1LF1RE_0RD---_0LA0RB_0RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4073_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE0LF_0RF0LB_0RD0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4073_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE1RD_0RB---_1RB1LF_0LB0RE_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4073_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1LE0LD_1RC0LE_0RG1RC_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4073_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1RA0RG_1RC1LE_1RD1LC_0RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
