(* RRBA7_4157.v — 5 machine-checked BB(7) RRBA proofs (shard 4157) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4157_00 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RG_0RD1LE_1LF---_1RA0LG_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4157_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RF_1LE---_1RA0LF_0LB0LG_1LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4157_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LD_1LE0LC_1RA1RF_---1LD_1RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4157_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4157_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0RF_1RE0LD_0LF0RG_---1LG_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
