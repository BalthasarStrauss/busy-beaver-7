(* RRBA7_4077.v — 5 machine-checked BB(7) RRBA proofs (shard 4077) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4077_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LC_1RF0LG_1LF1LD_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4077_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_1LE---_0LB0LG_0LA0RB_0LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4077_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LA0LD_0LE1RC_0LC---_1RG0RF_1RC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4077_03 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LD_1LE1LA_1RA1LF_0LG1RG_0LE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4077_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RA_1RE0LD_0RF0RE_0LC1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
