(* RRBA7_2124.v — 5 machine-checked BB(7) RRBA proofs (shard 2124) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2124_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RB_1LE1LF_0RD1LC_0LA---_1LG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2124_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LA0LD_0LB0LC_1RG0RB_1LG1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2124_02 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RC0RD_1LB1RE_1RF0RD_1RD0RG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2124_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0LG_0LF1LA_1RF0RB_0RC0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2124_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_0RE0RC_1LF1RG_1RF1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
