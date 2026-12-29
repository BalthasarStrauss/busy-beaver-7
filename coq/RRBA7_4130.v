(* RRBA7_4130.v — 5 machine-checked BB(7) RRBA proofs (shard 4130) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4130_00 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD---_0LE0LF_0RA1LD_1LE0LG_1LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4130_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RC_1LE1LC_0LF1LA_0LG0LG_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4130_02 : ~halts (TM_from_str "1RB0RD_1RC0LA_0RD1RF_0LE---_1LB0RG_1RE1RA_1LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4130_03 : ~halts (TM_from_str "1RB0RD_1RC1RC_1RD0RB_1RE1LF_1LD0RF_1LA1RG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4130_04 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA0LG_0RF1RA_0LD1RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
