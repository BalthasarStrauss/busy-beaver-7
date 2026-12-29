(* RRBA7_4196.v — 5 machine-checked BB(7) RRBA proofs (shard 4196) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4196_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1LE0LD_1LA0LF_0LB0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4196_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LG_1RF0LE_0LD0LC_1RA0RF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4196_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LB1LD_1LE1RE_0RA0LD_1RG0LC_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4196_03 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RD1RD_0LE0LG_1RA0LF_---1LD_1RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4196_04 : ~halts (TM_from_str "1RB1RD_0RC0RF_0LD0RA_1LE0RC_0LA0LB_1LB0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
