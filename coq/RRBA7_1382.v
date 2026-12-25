(* RRBA7_1382.v — 30 machine-checked BB(7) RRBA proofs (shard 1382) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1382_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG0LD_1LA1LF_1RD0RE_---1RE_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RG1LD_1LA---_0RB0LA_0LC0RB_1LG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_03 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LG1LD_1RE1LF_0RA0RD_1LA0LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LE_1LB1LG_1RA0RF_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_05 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RC1RD_1LE1RG_0LB0LF_0LE0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LD0LB_1RA1RE_0RF0RC_0LC0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_07 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE1LD_0RA0RB_1RA0LD_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_08 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_1RG1LE_1LB0RD_1LG0LA_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_09 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RC_1LE0RB_0RG0LB_0LA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LF_1LA0LG_1LC---_1LG1RF_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LD_1LA0RB_1RB0LD_1LC1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_12 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_1LA0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RF_1RE0LF_1LD0RB_1LG---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LE_---0LE_1RG1LF_0RD1LC_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_15 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LG_1LE0LA_1LA1RF_---0LC_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_16 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD0RE_0LA---_1LB1RE_1LG0LB_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_17 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_18 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RA_0LB1LE_1LF0LD_0LA---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_19 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RE_1LE0RG_1LA1RE_0LD0LA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_20 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RG_0LE1LC_1LA0RF_1RC---_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_21 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1RE1LF_0RA0LB_0RG0LF_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_22 : ~halts (TM_from_str "1RB1RB_1RC1RC_0LD1RG_---1LE_0LG1LF_1LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_23 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RC_1LE0LG_0LD1LF_0RF0LA_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_24 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD1RA_1LA0LE_---1LF_0LG1LD_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_25 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RG0LD_0RE0LF_1LD1LA_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_26 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RG_0RA1LE_0LA1LF_1LB0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_27 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1RD_---0LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_28 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RC0LF_0LC0LG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1382_29 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RG_1LE0RG_1LG1LF_1RC1RF_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
