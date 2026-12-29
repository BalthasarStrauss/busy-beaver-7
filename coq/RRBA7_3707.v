(* RRBA7_3707.v — 5 machine-checked BB(7) RRBA proofs (shard 3707) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3707_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0RE0LB_0RG1RB_1RA---_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3707_01 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RE_1RA0LC_1LD1LE_---1RG_0RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3707_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0LB_1LE---_0RF1LC_0RG1RF_0RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3707_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD---_0LE0LE_1RG1LF_0RF1LD_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3707_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF0LC_1RB---_0RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
