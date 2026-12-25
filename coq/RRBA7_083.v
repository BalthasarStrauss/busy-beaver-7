(* RRBA7_083.v — 5 machine-checked BB(7) RRBA proofs (shard 83) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_083_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LA_0RB0LD_1LA0LE_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_083_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LE_1LF0LB_0LA0LA_1LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_083_02 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_1RG1LE_0RA0LB_1RD1RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_083_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RB_0LG1LA_0RA---_0LC1LF_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_083_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_---0LA_0LF0RA_0RB1LG_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
