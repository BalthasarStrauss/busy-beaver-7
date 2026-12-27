(* RRBA7_2341.v — 5 machine-checked BB(7) RRBA proofs (shard 2341) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2341_00 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RE_0LE0RA_0RC1LF_1LG0LA_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2341_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RC_1LE1LA_1RF0LE_1LA1RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2341_02 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LE0RD_0RB0RB_0LF0LG_1LA0LF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2341_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RD_1LE---_0RE0LF_1LA1RD_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2341_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LA_1LF0RA_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
