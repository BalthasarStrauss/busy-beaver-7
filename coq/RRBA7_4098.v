(* RRBA7_4098.v — 5 machine-checked BB(7) RRBA proofs (shard 4098) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4098_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_0LA---_1RE1LF_1LA0LE_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4098_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LB1RC_1RC1RF_1RA0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4098_02 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LD1LB_1RE0LC_0LG0RA_0RD---_1LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4098_03 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LE1RD_0RE0RC_0LA0RF_0RC0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4098_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD0LC_0LE1LF_1RA0RF_0LG1LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
