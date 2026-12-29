(* RRBA7_3912.v — 5 machine-checked BB(7) RRBA proofs (shard 3912) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3912_00 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RE0LD_0LB1LF_1RD0RC_1LG1RE_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3912_01 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD1RC_1LE0RG_1LF0LD_0RC0LD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3912_02 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LA1LD_1LB---_1RF0LB_1RG0LB_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3912_03 : ~halts (TM_from_str "1RB0RC_0LC1LB_0LD1LC_1RE1RG_0RF1RG_1RA0RE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3912_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA0LB_1RE0RF_0RG1LA_1RA---_0LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
