(* RRBA7_664.v — 5 machine-checked BB(7) RRBA proofs (shard 664) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_664_00 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RD_1RF1LE_1LD0LE_---0RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_664_01 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1RG0RD_1RA1RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_664_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0RD1LE_1RF0LC_0RD1RA_0LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_664_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_1LF1LA_1RG---_0RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_664_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LA_0LD0RB_0RF0LC_1RA1RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
