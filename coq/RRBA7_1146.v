(* RRBA7_1146.v — 5 machine-checked BB(7) RRBA proofs (shard 1146) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1146_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC0LE_1LF1LG_1LD---_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1146_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA1LD_1RC1RG_1RG1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1146_02 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD1LB_0RE1RE_0LB0RD_1LE0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1146_03 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD1RG_1LB1RA_0LF0LE_1RF0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1146_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LB0RE_1LF1LG_0LA0LC_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
