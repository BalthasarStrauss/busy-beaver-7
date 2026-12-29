(* RRBA7_4074.v — 5 machine-checked BB(7) RRBA proofs (shard 4074) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4074_00 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RD0LC_0LB0RE_1RD0RF_0RD1RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4074_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LE0RF_0LA1RD_1LE0RE_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4074_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD1RF_1RC1LA_1LD1RC_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4074_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LF1RE_1LD1LA_0RB1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4074_04 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_0RB0RE_1LF1RG_0LD0RB_0RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
