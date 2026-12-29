(* RRBA7_3797.v — 5 machine-checked BB(7) RRBA proofs (shard 3797) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3797_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1RE0RG_1LA0LF_1LE1LE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3797_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0RD0LB_1RG---_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3797_02 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RA_1LF0LA_0LC0RE_0RB0LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3797_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE1LA_1RF0RA_1RB0RE_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3797_04 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1RG_1RF1RG_0LE0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
