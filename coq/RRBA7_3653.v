(* RRBA7_3653.v — 5 machine-checked BB(7) RRBA proofs (shard 3653) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3653_00 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RE0LD_1LB0LA_1LD0RF_1RE1RC_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3653_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LE0LG_1RB1RA_1LB---_1LB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3653_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LA0RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3653_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1LD---_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3653_04 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_1RF1LE_1LF0LG_0RG1RB_1LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
