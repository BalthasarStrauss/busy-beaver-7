(* RRBA7_449.v — 5 machine-checked BB(7) RRBA proofs (shard 449) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_449_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RF_1RB1LB_1RG1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_449_01 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1LG0LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_449_02 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD0RE_1LB0RA_1RC0LD_0LA0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_449_03 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RG0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_449_04 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
