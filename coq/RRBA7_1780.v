(* RRBA7_1780.v — 5 machine-checked BB(7) RRBA proofs (shard 1780) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1780_00 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0RE_1LE1LB_0RB0LD_0LG---_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1780_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA1LD_1RF0RA_0LA0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1780_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RE0LD_0RB0LD_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1780_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_0LE1LB_1RA0LB_0LE0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1780_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LA_0RE1LE_1LC---_1LG0LA_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
