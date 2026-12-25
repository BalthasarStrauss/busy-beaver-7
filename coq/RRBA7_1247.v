(* RRBA7_1247.v — 5 machine-checked BB(7) RRBA proofs (shard 1247) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1247_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RC_0LE0LA_1LB0LB_1LG0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1247_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE0RG_1RA---_1RE0RB_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1247_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1RG_1LA---_1RA0RB_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1247_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RE_1LA0RD_1LF1RF_0RD0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1247_04 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_0LD1LE_1LF1RG_1RB0RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
