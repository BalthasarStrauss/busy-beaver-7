(* RRBA7_4042.v — 5 machine-checked BB(7) RRBA proofs (shard 4042) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4042_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA1LD_1LA0LG_0RA1RF_1LD---_1LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4042_01 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1LD_1RA1RE_0RB0LF_0RA0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4042_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE1LD_0LB0LE_1LF0LD_1RA---_1RB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4042_03 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD1RE_0LD1LA_0RC0LE_1LG0LB_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4042_04 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LG_0RF0RA_1LC0RE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
