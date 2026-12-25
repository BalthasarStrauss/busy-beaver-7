(* RRBA7_580.v — 12 machine-checked BB(7) RRBA proofs (shard 580) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_580_00 : ~halts (TM_from_str "1RB0LF_0LC1RA_---1LD_1LE0LG_1RF0RF_0RA0LB_0LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_01 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1RC_1LE---_0LG1LF_1RC0LA_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LD_1LE1RB_1RD0LC_---1LG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_03 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_0RE0LB_1LE1RF_0RC1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_1LG0RD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_05 : ~halts (TM_from_str "1RB0RB_0RC0RE_1RD0LG_0LE1RC_---1LF_1LC1LB_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF1RD_1LE1RD_0LG1LA_0LC0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_07 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0RD_1LE1RB_0RF0LB_0LD1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_08 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE1LG_1LF0RA_1RE1RC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_0LA1RD_0RF1LA_1RF0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_580_11 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0LC_0RG1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
