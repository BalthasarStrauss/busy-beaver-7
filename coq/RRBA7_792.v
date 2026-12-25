(* RRBA7_792.v — 5 machine-checked BB(7) RRBA proofs (shard 792) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_792_00 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RA_0LE0LD_1LA1LF_1RB1LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_792_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LF_1LE0RA_0LG0LA_1LE1RC_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_792_02 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1LD_1RE1LG_1RE1RA_1RC0RE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_792_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0RD_1LC0RE_1RF0LB_0RB1RD_1LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_792_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1RE0LG_0LF1LF_---1RA_0LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
