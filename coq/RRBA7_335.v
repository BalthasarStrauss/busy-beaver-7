(* RRBA7_335.v — 5 machine-checked BB(7) RRBA proofs (shard 335) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_335_00 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_0LC0LG_1RF1RD_0LF0RA_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_335_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LD0LE_1LF1LG_1LA---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_335_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1LF1LE_0LA0LD_1LA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_335_03 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_335_04 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0RE_1LE---_0RF0RF_1LA0LG_1LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
