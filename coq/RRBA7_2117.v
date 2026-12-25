(* RRBA7_2117.v — 30 machine-checked BB(7) RRBA proofs (shard 2117) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2117_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1RG_0LE0LF_0LD1RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_01 : ~halts (TM_from_str "1RB0LD_0LC0RA_1LD0RD_1LE1LB_0RE0RF_0RG1RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_02 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0RD1LE_0LF1LC_0LG---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RA_1LE1RD_0LF0LE_1LB1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_1LF1LE_0LG1LA_1RC1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_05 : ~halts (TM_from_str "1RB0LE_1LC---_0RE1LD_0LC0RF_1RC1LG_0RB1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_06 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RD0RG_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1LA0LD_0RG0LF_0LD1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LA_---1LC_1LF0RB_1LG1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LG1RD_0RB1RE_1LA---_1LA0LC_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD---_0LE1LE_0RA0RF_0RG0LB_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD0RB_1LA0RE_1RF0LD_1RC---_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_12 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RF0LA_0LF1RA_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LF_0LE0LD_0RF0LB_0RB0RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_14 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LA1LE_0LA0LF_1LG1LB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_15 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RB1RD_1RC0LE_0RF1LD_1RA---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_16 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_1LF0LC_1RC0LG_1RC0LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LF0RC_0RB1LC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_18 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD0RE_0LE1RG_1LF0LF_1LA1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_19 : ~halts (TM_from_str "1RB1LD_1LC1RC_0LD0LC_0LE0RG_0RF1LC_1RF1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_20 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LE0RD_1RC0RG_0RE0RA_0LB---_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_21 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG1LD_0LE0LA_1RF0RF_0RB1LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_1RG0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_23 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LD0LC_1RE0RB_1RF---_0RA1RD_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_24 : ~halts (TM_from_str "1RB1RB_1LC1LG_1RE0LD_0LE1RG_1LF0RG_0LB---_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_25 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LG1LD_1RD0RA_0LF0RD_1LD1LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_26 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG1LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_27 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LC0LD_0LE0LF_1RF0RE_1RA1RC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_28 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_0LE---_1LF0LC_0LB0RA_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2117_29 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_1RE1RE_1RG0RC_0LE0LC_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
