(* RRBA7_2413.v — 5 machine-checked BB(7) RRBA proofs (shard 2413) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2413_00 : ~halts (TM_from_str "1RB1LD_1RC1RD_0RD1RF_1RE0RB_1LE0LF_0RG0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2413_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LD_1LB0RE_1RF1LG_0LE0RA_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2413_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LE0RD_1LF0LC_1LD0LG_0RA---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2413_03 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_1LE0LD_1LF0LG_1RC---_0LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2413_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_0RD0LC_1LA1RB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
