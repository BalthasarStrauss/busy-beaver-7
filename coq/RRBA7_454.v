(* RRBA7_454.v — 14 machine-checked BB(7) RRBA proofs (shard 454) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_454_00 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_1LG0LF_1LA0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF1LD_1LE1RB_1RD0LC_---1LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_02 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_1LG1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB1LF_1RF0RA_0RG0LC_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_05 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_1RC0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC1LA_1RA0LC_1RC1LF_0RD1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_1LG1LE_1LF1LA_1RD0RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RF0RB_1RB0LG_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_09 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RC0RD_0RG1LE_1LB1RA_0LB0RE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LE_1LC0LG_1LA0RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LE---_1LF1RE_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_454_13 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RB_1RG0LE_0RG1LF_1LA0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
