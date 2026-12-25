(* RRBA7_096.v — 5 machine-checked BB(7) RRBA proofs (shard 96) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_096_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LE---_1LF1RE_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_096_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1RE1RG_1LF0RB_1LD1LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_096_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RG1RE_1LA1LE_1LB1LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_096_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_0LE1LD_1RE1RB_0RB1LF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_096_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_1LE1LG_---0LA_0LC1LA_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
