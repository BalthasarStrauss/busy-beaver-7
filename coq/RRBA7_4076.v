(* RRBA7_4076.v — 5 machine-checked BB(7) RRBA proofs (shard 4076) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4076_00 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD0RA_0RE---_1RF1RE_1LB0RC_0LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4076_01 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RA_1RD1LE_---1LF_0LA0LC_0LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4076_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0LE1LG_1RA0RE_1LC0RB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4076_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0RD_1LB---_1LF1RC_0LG0LG_1LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4076_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD0LG_0LE1RA_1LF1LE_0LB0LA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
