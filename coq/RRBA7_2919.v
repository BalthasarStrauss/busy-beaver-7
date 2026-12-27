(* RRBA7_2919.v — 5 machine-checked BB(7) RRBA proofs (shard 2919) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2919_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1LE0LG_1RA1LF_0LA---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2919_01 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1RE_1LA0LA_1RF1RA_---0LB_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2919_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RD_0RE0RA_0LF1RG_1LA1LE_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2919_03 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2919_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LA_0LE0LD_0RF0LA_0RA---_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
