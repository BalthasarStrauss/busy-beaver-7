(* RRBA7_1646.v — 30 machine-checked BB(7) RRBA proofs (shard 1646) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1646_00 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LD_0LE0RB_0RF1LF_1LC1LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RF_---1LE_1LG1LF_1RA0LG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_1LE0LE_1LF1LC_0RG0RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LC0LA_1LE1LG_1LA---_1RA0RF_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_04 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RD1LD_1LE0RG_1RA1LC_1RC1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_05 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RD1LC_1LF1RE_0RB0LC_1LG1RF_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0RC0LC_1RA---_1RA0LG_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LG_0LE0LD_0RF0LB_0RB---_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_0LA0LF_1LB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LB0LF_0RC1LG_1LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_10 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LB1LE_0LA0LF_1LG1LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_11 : ~halts (TM_from_str "1RB0RC_1LA---_1LF0LD_0RE0LG_1RF1RE_1LD1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_12 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LE0RD_1LF1RC_0RG0LF_1LB---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD0RA_0LE1RC_1LB1LF_0LA0LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_14 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LA1LD_0RE0LC_---1RA_1LD1RG_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_15 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_0LE1LE_0RF1LF_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1RA1RE_0LF0RC_1RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_17 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RA0LD_0RB1LE_1RB0LF_1RD1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_18 : ~halts (TM_from_str "1RB---_0LC1RD_0RC1LD_0LE0RG_1LF0LB_1LA1RC_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_19 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_1RE0RF_0RE0LA_1RB1LE_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_20 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LG_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RC1LD_1LE0RD_1RE0LF_1LG1RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_22 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LF1LD_0RE1LA_---1RA_0LC1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_23 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC0RB_1LE1RD_1LF1LA_1LG1LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_24 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LB0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_25 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC0LE_1LF1LE_1RC0LG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_26 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RB1LD_1LE1LC_1LF0RA_0RG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_27 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LB_0RA1LD_---1RF_0RG1RG_0LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_28 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0RF_1LB1RD_0RA1LF_0LG0LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1646_29 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1LG_1LE0RC_0LF0LE_1RF0RD_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
