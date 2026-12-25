(* RRBA7_596.v — 5 machine-checked BB(7) RRBA proofs (shard 596) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_596_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0RB_1RG---_1RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_596_01 : ~halts (TM_from_str "1RB---_1LC0LA_1LD0RC_1RE1LB_1LF1RE_1RC1LG_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_596_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1RG---_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_596_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_0LE0LD_1RF0RC_0RA---_1RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_596_04 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LF1LD_0RB0LF_1RA0LA_1RB0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
