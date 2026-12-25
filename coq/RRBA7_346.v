(* RRBA7_346.v — 12 machine-checked BB(7) RRBA proofs (shard 346) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_346_00 : ~halts (TM_from_str "1RB0LB_0LC1LG_0RC1RD_1LE1RF_---1LF_1LA0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1LA0RB_0RF0RC_1RD---_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_02 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RB_1LA0LE_1LB1LF_1LE0RG_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_0LF1LA_1RF1LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RA1RD_1LE0RD_1LG1LF_1RA---_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RB_1LE0LG_1RC1LF_0LA1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_1LE1RD_1LB0LG_1RC0LE_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LG1LE_0RB0LA_1RB0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_---1LA_1LE1RB_0RD0LF_0LG1LC_1RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD1LB_1RC0LF_0LF0LA_1RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LG_---1LA_0RB0RC_1RA1RE_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_346_11 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LF_---0LE_1LC1LG_0RE0RA_0LF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
