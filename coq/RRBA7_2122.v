(* RRBA7_2122.v — 5 machine-checked BB(7) RRBA proofs (shard 2122) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2122_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LA0LF_0RC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2122_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RG_0LB1LC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2122_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RC1LD_1RE---_1LA1RE_1LE0LG_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2122_03 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD1RG_1LE0RB_1LA0LF_0RC0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2122_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1RE0RA_1RE1LD_1RG0RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
