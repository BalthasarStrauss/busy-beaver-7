(* RRBA7_157.v — 5 machine-checked BB(7) RRBA proofs (shard 157) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_157_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA0LF_1LC0RA_1LG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_157_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB0RE_1LB1LD_1RA1RD_0RG1LB_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_157_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RD_0RB0LE_0LA1LD_---0LG_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_157_03 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RC_1RE0LC_1RF0RB_0LA0RA_0RG1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_157_04 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LF1LD_1RE0LC_---1RA_1RG0LA_0RG1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
