(* RRBA7_034.v — 5 machine-checked BB(7) RRBA proofs (shard 34) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_034_00 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1LC_1RE0RC_0LD1RF_1RG0RE_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_034_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD1RB_1LE1RF_0RD1LB_1LE0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_034_02 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RG_1LE0RB_0RE0LB_0LA0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_034_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RA_1RE1LD_1LD1RF_1LA0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_034_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_0RF1RD_1RG---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
