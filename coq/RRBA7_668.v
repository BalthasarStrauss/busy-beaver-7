(* RRBA7_668.v — 5 machine-checked BB(7) RRBA proofs (shard 668) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_668_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_0LG1LA_1RC1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_668_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE1LD_0LB---_1LF1RE_1RE1LG_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_668_02 : ~halts (TM_from_str "1RB0LB_1LC1RA_---0LD_1RE1RD_1LF0RD_1LA0LG_0LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_668_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RE_1RC1LD_1RF0RC_1RG0RB_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_668_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LF1LD_0LE0LC_1RA0LF_1LE1LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
