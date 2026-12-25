(* RRBA7_1776.v — 5 machine-checked BB(7) RRBA proofs (shard 1776) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1776_00 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD0RG_1RE1LD_1LA1RF_1RD0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1776_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RF_0RE1LA_1LD0LA_1RG0RD_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1776_02 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RD_1RE0RB_1LF1RC_1LG0LF_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1776_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LG_0RE0LF_1LF0RF_0LC0LB_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1776_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_0RD0RB_1LE1RA_0LF1RG_0LA0RB_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
