(* RRBA7_3954.v — 5 machine-checked BB(7) RRBA proofs (shard 3954) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3954_00 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0LA_1RE1RG_0RC0RF_1RC---_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3954_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1RD_1RC0RE_1RD0RG_1LA0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3954_02 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RD1RC_0LE1RG_1LF0LB_0RC0LA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3954_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RF_1LE1RC_0LA0LG_0RA1LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3954_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RF_1RC1LE_1LA0LD_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
