(* RRBA7_4146.v — 5 machine-checked BB(7) RRBA proofs (shard 4146) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4146_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LD0LC_0LE1LE_1RA0RF_0RG1LG_1LB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4146_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LF_1RF0RG_0RA0RA_0LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4146_02 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LF_1RF0RG_1RG0RA_0LF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4146_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA0LB_0RD0RE_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4146_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_1RF1RB_0LD0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
