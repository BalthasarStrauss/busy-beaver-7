(* RRBA7_3664.v — 5 machine-checked BB(7) RRBA proofs (shard 3664) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3664_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD1LE_1RE---_1LF0LG_0RA0LC_1LE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3664_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LA_1RF1LG_1RB0RG_1RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3664_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RD_1LA0LF_0RB1RF_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3664_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LE_0LD1LE_1RF0RA_1LC0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3664_04 : ~halts (TM_from_str "1RB0LG_1LB1LC_0LD0LE_1RC0RE_1RF0RE_1LA0RD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
