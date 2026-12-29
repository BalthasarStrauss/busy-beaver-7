(* RRBA7_3704.v — 5 machine-checked BB(7) RRBA proofs (shard 3704) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3704_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_1LC0RF_1LG0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3704_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0LE1LG_1RA0RE_1LC0RF_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3704_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RE0RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3704_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LF0LD_1LE0LD_0LC0LG_1RA---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3704_04 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD1LB_1RE0LC_---0RF_1RB1RG_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
