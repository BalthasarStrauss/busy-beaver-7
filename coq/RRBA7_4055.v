(* RRBA7_4055.v — 5 machine-checked BB(7) RRBA proofs (shard 4055) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4055_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LD1RC_0LG0RE_0LB1LF_1RA---_1RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4055_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA1LD_1RA0LE_1LF---_0RF0LG_1LC1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4055_02 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LC_0RE1RA_0LB1RF_0RG---_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4055_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RC_1LE1LC_0LF1LA_1RE0LG_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4055_04 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RA1LD_---1LE_1RA1LF_0LE0LG_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
