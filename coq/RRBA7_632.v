(* RRBA7_632.v — 5 machine-checked BB(7) RRBA proofs (shard 632) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_632_00 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1RE0LB_1LF0RE_1LG0LA_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_632_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_0LD1RE_1LA---_1RA0RG_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_632_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LD0LE_1LF1LG_1LA---_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_632_03 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD---_1LE0LB_1RF0LF_0RG0RF_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_632_04 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_0LE1LB_0RF0LF_1LG0RB_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
