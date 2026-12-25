(* RRBA7_453.v — 5 machine-checked BB(7) RRBA proofs (shard 453) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_453_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD---_1LE1RA_1RF0RF_0LB1RG_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_453_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF1LD_1LE0RF_1RA1LG_0RG0LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_453_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RC_0RE0LA_1RF1LG_1LG---_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_453_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RE1LD_1RB0RG_1RD1LF_0LE0LF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_453_04 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1RA_0RE0LD_1LA---_0RG1RA_1LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
