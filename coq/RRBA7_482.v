(* RRBA7_482.v — 5 machine-checked BB(7) RRBA proofs (shard 482) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_482_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_0LG0LE_0RC1RF_0LD---_1RE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_482_01 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0LB_1RE0RD_0LF1LE_1LG0RA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_482_02 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RE_0LF1RB_0RG1RA_1RG0LF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_482_03 : ~halts (TM_from_str "1RB1RC_1RC1RE_1RD0LG_1LB---_1LC1RF_1LF0RB_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_482_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_0LF0LB_0RA1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
