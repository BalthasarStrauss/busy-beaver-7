(* RRBA7_4036.v — 5 machine-checked BB(7) RRBA proofs (shard 4036) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4036_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LA0LG_1RB1RA_1LB---_1LB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4036_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RB1LF_1RE1RA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4036_02 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RC0LB_1LE1RA_---0LF_0RG1RB_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4036_03 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD0LB_1LE---_1RF0LC_0RG1LG_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4036_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RE0LD_1LB0RF_0LD1RE_1RA---_0RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
