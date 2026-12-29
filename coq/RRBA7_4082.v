(* RRBA7_4082.v — 5 machine-checked BB(7) RRBA proofs (shard 4082) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4082_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RA---_0RB0RG_1LE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4082_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_0RA1LE_1RF1LA_0RE0LG_0LD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4082_02 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1RF_0RD1LE_0LF1RB_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4082_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LC0RA_1RE1LG_1RF0RE_1RG0LD_0LF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4082_04 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD0RG_0LD0RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
