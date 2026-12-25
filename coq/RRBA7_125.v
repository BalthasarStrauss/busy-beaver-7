(* RRBA7_125.v — 30 machine-checked BB(7) RRBA proofs (shard 125) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_125_00 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD0LC_1RE0RE_1RA0RF_1RE1RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LA_1RE0RC_1RA1RB_0LG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0LF_1LC1RE_1LD0RE_1LA0RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_03 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_0RA0LF_---0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE0LD_0LB1LC_1RF0RA_0RC1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE0LD_0LB1LC_1RF0RA_1LF1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_06 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1RC_1LE---_0LG1LF_1LC0LA_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LA1LG_0RA0LG_1RC0LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LG0LD_1LE0LC_0LF0RB_1RA0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_09 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1LD_1LE1LA_1RF1LG_1RG0RF_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_10 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0LE_1RC1LE_0RF0LC_1RA0RE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_11 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD1RA_1LE1RA_0RF0LE_0RC0LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RG_1RA0LE_0LF0RA_0RD1LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_1LC0LG_1LC1RB_0RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_0RG1RB_0LC0RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_0RF0RE_1RD1LC_1LA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_16 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RC_1LE1LF_0LA1RB_0LB0LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_17 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RF1LA_1RB0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_18 : ~halts (TM_from_str "1RB0RA_0RC0RE_0LD0LG_1LE0LD_1LF0LC_1RF0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LG0LD_1LE0RD_1RA0LF_0LB0RE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_20 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LD0LF_0RC1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_21 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RB_0LE0LD_1RA1LF_0LD0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LF1LA_1RE1RE_1LF0RE_1LB1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1LF1LG_1RF0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_24 : ~halts (TM_from_str "1RB0RD_1LC---_1RD1RA_1LE0RE_0RF0LG_0LC1RC_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_25 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_26 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RB1RG_0RD0LF_0LA---_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_27 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD0LA_1LE0RG_1LA1LC_0LD0RD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_28 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1RE0LG_1RE1RF_1RC---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_125_29 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LC_1LE1LG_0RA---_0RB1RF_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
