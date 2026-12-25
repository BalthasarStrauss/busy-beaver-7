(* RRBA7_441.v — 5 machine-checked BB(7) RRBA proofs (shard 441) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_441_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LE1RD_1LB0LF_0LG0RD_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_441_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD0LB_0LE0LG_1RF0RF_0RA0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_441_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_1LE0LD_1LB1LA_1RG1LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_441_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE0LG_0LA1LC_1LC1LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_441_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1RF_0LA0LE_1LG0RC_0LA0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
