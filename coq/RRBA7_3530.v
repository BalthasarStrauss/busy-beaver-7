(* RRBA7_3530.v — 5 machine-checked BB(7) RRBA proofs (shard 3530) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3530_00 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LE_1LE1RD_0RB1LG_1LF0LD_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3530_01 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RC_1RE0LD_0LB1RF_1RG0RA_0RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3530_02 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_1RE1LC_1RA0RF_0RC1RG_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3530_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG0LC_1RD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3530_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RC_1LA0LE_1LD0LF_1RA1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
