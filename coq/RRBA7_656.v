(* RRBA7_656.v — 5 machine-checked BB(7) RRBA proofs (shard 656) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_656_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0LE_0LA0RB_0RF---_1LE1RG_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_656_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LA1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_656_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1LF_1LA1LG_1RF---_1RB0LC_1RF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_656_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RB_0LD0LE_1RA1RC_1RE1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_656_04 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RC_1RE1RC_0LF1LC_0LA0LG_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
