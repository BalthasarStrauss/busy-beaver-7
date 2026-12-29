(* RRBA7_3411.v — 5 machine-checked BB(7) RRBA proofs (shard 3411) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3411_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RF_1LE---_0LF0LA_0RG1RD_1RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3411_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1RC_0LB0LF_0LC1LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3411_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1RC_0LB0LF_0LC1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3411_03 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_1RE0RA_1LC0LA_1LC0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3411_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LG0LE_1LC1LF_1RB0LC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
