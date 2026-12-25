(* RRBA7_917.v — 5 machine-checked BB(7) RRBA proofs (shard 917) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_917_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RC_0RE0LA_1RF1RC_1RG---_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_917_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0LE_1LE1RF_0LA0RG_1RG0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_917_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG1RA_1LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_917_03 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LB1RD_1LC1RE_1RC0RB_---1LG_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_917_04 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD---_1LE1RG_0LA0LE_1RD1LA_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
