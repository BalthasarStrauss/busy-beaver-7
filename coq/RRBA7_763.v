(* RRBA7_763.v — 5 machine-checked BB(7) RRBA proofs (shard 763) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_763_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_0RF0LE_1LA1LE_1RB0RG_1RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_763_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LE0LA_1LA0RE_0RB1RE_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_763_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LD0LC_1RE0LF_1RB0RA_1RA1LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_763_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RE0LF_1RB0RE_1LA---_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_763_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_1LB0LF_1LA0RF_1RC1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
