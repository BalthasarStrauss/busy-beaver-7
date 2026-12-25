(* RRBA7_1890.v — 5 machine-checked BB(7) RRBA proofs (shard 1890) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1890_00 : ~halts (TM_from_str "1RB1RD_1LC0RD_0RD1RA_1LE0RC_1LG0LF_---0LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1890_01 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LC_0LE1RG_1RA1LE_1LG0RA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1890_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0RG_0RB1LA_0LA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1890_03 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1890_04 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LD0LG_1RE1LE_1LF0RF_1LA1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
