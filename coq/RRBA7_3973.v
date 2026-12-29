(* RRBA7_3973.v — 5 machine-checked BB(7) RRBA proofs (shard 3973) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3973_00 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1RD_0RB0RE_1LF1RG_0LD0RF_0RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3973_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD0LC_0LE1LF_1RA0LG_0RE1LB_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3973_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD0LC_0LE1LF_1RA1RF_0LG1LB_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3973_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC1LD_1RE0LA_0RB0RF_1RG1RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3973_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RF1LA_1LF1RE_1RB0RD_0LE0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
