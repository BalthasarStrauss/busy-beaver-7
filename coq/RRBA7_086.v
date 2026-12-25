(* RRBA7_086.v — 5 machine-checked BB(7) RRBA proofs (shard 86) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_086_00 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LG0RD_1LE1LF_0RE1LA_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_086_01 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RE_0RC1RF_0RB1LG_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_086_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RB_1LE---_0LG1RA_1LA0LE_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_086_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RG---_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_086_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LA_1RB1LC_1RC1RE_0LG0LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
