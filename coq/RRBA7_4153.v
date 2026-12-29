(* RRBA7_4153.v — 5 machine-checked BB(7) RRBA proofs (shard 4153) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4153_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LF_0RB1RD_1LA1LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4153_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD1RC_1LA1RE_0LF0RA_1RA0LD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4153_02 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RD0LB_0RC1RE_1RF0RG_1RB0RF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4153_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LC_1LC1RG_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4153_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1RA0RG_1RC1LE_1RD1LC_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
