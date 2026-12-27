(* RRBA7_2321.v — 5 machine-checked BB(7) RRBA proofs (shard 2321) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2321_00 : ~halts (TM_from_str "1RB1RA_0RC0LD_0RD1RC_1LD0LE_1RB1LF_1LG0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2321_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LF_1LD---_0RG0RD_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2321_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RF_0RE1LA_1LD0LA_1RG1RB_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2321_03 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RG_0LE0LB_1RA0LF_0LD1LF_0RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2321_04 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RA1RD_0LA0RF_1LB1RC_---0RG_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
