(* RRBA7_2946.v — 5 machine-checked BB(7) RRBA proofs (shard 2946) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2946_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD---_0LB1RF_0RD1LD_1RA1LG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2946_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LC0LD_1LE0LG_1RA0RD_1RE---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2946_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LC_1LE0LF_1RB1RA_1LA0LG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2946_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD---_1RE1LD_1RF0RA_---1RE_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2946_04 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LC_1LE0RA_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
