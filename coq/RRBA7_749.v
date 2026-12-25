(* RRBA7_749.v — 5 machine-checked BB(7) RRBA proofs (shard 749) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_749_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_0RE0LB_1RF1RE_1LD1RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_749_01 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RG_1RF0LE_---1LC_1RB1RD_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_749_02 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RC1RE_1RG0RF_---0RD_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_749_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1LD_0RD1RE_1RB0LA_1LC0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_749_04 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LC1RD_---1RE_0RF0LA_1LE1RG_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
