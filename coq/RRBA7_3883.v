(* RRBA7_3883.v — 5 machine-checked BB(7) RRBA proofs (shard 3883) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3883_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_1LE1RD_1LA0LE_1RG---_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3883_01 : ~halts (TM_from_str "1RB0LF_1LC1LD_---1LA_1LF1RE_1RB0RD_0LE0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3883_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD0LE_1LE0RD_0LB1LF_1LC---_0RD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3883_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA1RF_0RA1LF_0LA0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3883_04 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0RC_0RB0LE_1LD0LF_0LD---_0LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
