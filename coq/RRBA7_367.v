(* RRBA7_367.v — 18 machine-checked BB(7) RRBA proofs (shard 367) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_367_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LE1LA_0RG0LC_0LB1LF_1RD---_0RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1RE1LE_0RB1LA_1RG0RF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RD_1LE0RA_0RB1LF_0LA---_0LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_0LG1LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RC0RD_0RF0LE_0RD0LA_1LG1RF_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LB_1LE1RD_0RB1LF_0LA0LE_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_06 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LE_1RA1RD_1LG0LF_---1LC_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_07 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0LA_1LE---_1RG0LF_1LG1LE_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1RD1LE_1LF0LC_1LB---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_---0LD_1RE0RE_0RF1LB_1LE1RF_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_10 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_11 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD0RG_0RE0LF_1RF1RE_1LB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_12 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RD1LB_1LB1LF_1LF0LG_1RA0RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LD_1RE1LB_1LA0RB_0LB---_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_14 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB0LE_0RF0RC_1LA1RD_1LE1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RE_1RC1LB_1RC1RA_1RG0LC_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_16 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0LE1LC_1RF1RF_0RE0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_367_17 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1RD1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
