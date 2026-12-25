(* RRBA7_360.v — 5 machine-checked BB(7) RRBA proofs (shard 360) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_360_00 : ~halts (TM_from_str "1RB0RE_1RC1LA_1RD0RC_1LE0RF_1LB0LD_0RE1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_360_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1LA_1RE0LF_0RB0RD_0LA1LD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_360_02 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_360_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_0RD---_0LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_360_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0LB_0LE1LC_0RE0RF_---1RA_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
