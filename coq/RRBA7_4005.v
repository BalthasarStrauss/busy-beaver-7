(* RRBA7_4005.v — 5 machine-checked BB(7) RRBA proofs (shard 4005) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4005_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0LD_0RF1RG_1RC0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4005_01 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD---_0RE0LD_1RF1RD_0LG1RA_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4005_02 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE0LA_0RF0RF_1LF1LB_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4005_03 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_0LE---_0LG0LF_1LE1LA_0RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4005_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RB0LE_0RG1RF_1LA---_1RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
