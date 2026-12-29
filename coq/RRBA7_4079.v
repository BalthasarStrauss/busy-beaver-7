(* RRBA7_4079.v — 5 machine-checked BB(7) RRBA proofs (shard 4079) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4079_00 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LC_0RE1RA_0LB1RF_0RG---_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4079_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LD0RA_1RE1LD_1LF1RC_1LA0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4079_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD0RE_1RE0LE_0RF0LC_1LC1RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4079_03 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_1LC1LG_1RF1RA_1LD0LA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4079_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RC1RE_0LF1LG_1LA1RF_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
