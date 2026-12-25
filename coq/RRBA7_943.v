(* RRBA7_943.v — 5 machine-checked BB(7) RRBA proofs (shard 943) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_943_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_1LE1RG_1LF0LE_1LA1RF_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_943_01 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LB1RD_1LE0RC_1RF0LE_1RA---_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_943_02 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LA0LE_1RG1LF_1LB1RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_943_03 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_1LB1RD_1LC1LE_0RA1RG_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_943_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_0LG1RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
