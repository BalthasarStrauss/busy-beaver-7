(* RRBA7_3946.v — 5 machine-checked BB(7) RRBA proofs (shard 3946) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3946_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1RD_1LE0RB_1RF0LE_1RC0LG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3946_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0LF_0RE1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3946_02 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD0LA_1RE0LB_1RF1RC_1LA---_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3946_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1LF_1LE---_1LA0LD_1RF0RG_0RE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3946_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD---_0RD0RE_1LF0RB_0LF1RG_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
