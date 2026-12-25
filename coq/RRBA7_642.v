(* RRBA7_642.v — 5 machine-checked BB(7) RRBA proofs (shard 642) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_642_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RE_1RE0LD_1LA1RA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_642_01 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LB_1RE0LA_1LF1RD_0LG0LF_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_642_02 : ~halts (TM_from_str "1RB---_1LC0RC_1LD0LC_1RE1LD_1RG1RF_1RD0RE_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_642_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RB_1LA0LD_1RF0RB_0RC0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_642_04 : ~halts (TM_from_str "1RB1LB_1RC0RA_0RD1RF_0RE1LA_1LB1RG_1LD0LF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
