(* RRBA7_3947.v — 5 machine-checked BB(7) RRBA proofs (shard 3947) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3947_00 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD0LB_1LB0RE_0RD1RD_0LA---_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3947_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RG_1LE---_1LF1RF_1LA0LE_0RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3947_02 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB1LD_1RA0LF_0LA0LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3947_03 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LB0RF_1RF1LE_0LA0LD_0RE0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3947_04 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD1LF_1LE0RG_1RF0LB_1LB1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
