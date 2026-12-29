(* RRBA7_4054.v — 5 machine-checked BB(7) RRBA proofs (shard 4054) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4054_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_0LB1RF_0RD1RA_1RA---_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4054_01 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LE_1LB0RF_0LC0LF_0LA0RB_0RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4054_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_0RE---_1LF0LA_1RE1RG_1LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4054_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1RA0LF_0LB0LG_1LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4054_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RA_1RE0LD_0RF0RE_0LC0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
