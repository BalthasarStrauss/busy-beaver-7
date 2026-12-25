(* RRBA7_764.v — 5 machine-checked BB(7) RRBA proofs (shard 764) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_764_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LD_1RF0RE_0LA1LE_1LC1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_764_01 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0LC_0RE1RE_0RB0RF_1RG---_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_764_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LG0RE_1LA0LF_1RC---_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_764_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_0LF0LA_1RG0RD_1RG---_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_764_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RE_0RA1LB_0RF0LG_1RA---_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
