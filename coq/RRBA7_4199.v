(* RRBA7_4199.v — 5 machine-checked BB(7) RRBA proofs (shard 4199) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4199_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD0RE_1LF1RE_0LE1LF_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4199_01 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD1RD_1RE0RC_1RF1LA_1LG1RA_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4199_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1LC_1RE1LB_1RF0RG_1RG0LC_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4199_03 : ~halts (TM_from_str "1RB---_0LC1RG_0RD0LD_1RE0LB_0RF1RA_1LA0LD_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4199_04 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RC1LD_1RF1LC_1RA0RB_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
