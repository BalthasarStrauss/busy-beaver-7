(* RRBA7_4059.v — 5 machine-checked BB(7) RRBA proofs (shard 4059) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4059_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1LE0LD_1RA0LC_0LD1LE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4059_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE1LE_1LB0LC_0RC1LD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4059_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1LE0RE_0RB1RF_1RA1RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4059_03 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LE1RD_1RC0RA_1LG0LF_1LB1LE_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4059_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LA_0RE---_1LE1LC_1LC0RG_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
