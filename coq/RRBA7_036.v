(* RRBA7_036.v — 5 machine-checked BB(7) RRBA proofs (shard 36) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_036_00 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LC_1RE---_1LF0RE_1LG1LD_0LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_036_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE0LG_1LA1LF_0LD---_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_036_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RC_1LE0RC_1LB---_1LG0LA_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_036_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD0RD_1RE0LD_1LF0RB_0LA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_036_04 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD---_1LE0RE_0RF1LF_1LD1RA_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
