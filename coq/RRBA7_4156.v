(* RRBA7_4156.v — 5 machine-checked BB(7) RRBA proofs (shard 4156) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4156_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RG_0RE1LB_0LF---_1LB0RB_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4156_01 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RF_0LE---_1RE1LF_0LA0RF_0LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4156_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_0LC1LF_1RA1LA_1RB0RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4156_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LB1RC_1LA0LD_0RA0RF_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4156_04 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RA0LD_1LE1LD_1LC1LF_1RG1RF_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
