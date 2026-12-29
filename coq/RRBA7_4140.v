(* RRBA7_4140.v — 5 machine-checked BB(7) RRBA proofs (shard 4140) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4140_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1LD---_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4140_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RC1LD_0LB0LE_1LF0LD_1RA---_1RB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4140_02 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0LG_---1LE_1LF0LE_0RA0RC_0RF1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4140_03 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0RG_1RA0LE_1RD0RF_0LC---_1LF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4140_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0LC1RA_0LA0LC_0RA0RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
