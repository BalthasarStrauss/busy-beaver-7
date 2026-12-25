(* RRBA7_537.v — 5 machine-checked BB(7) RRBA proofs (shard 537) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_537_00 : ~halts (TM_from_str "1RB1RD_0RC0RE_1RD0LF_1LE1RC_1LC0LE_1RF1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_537_01 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RC_0LA1LE_0LG1LF_1RA0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_537_02 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_537_03 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RE1LD_1LB1RF_1RE0RE_0RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_537_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0LD_1LE0LE_1LB1LA_1LA---_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
