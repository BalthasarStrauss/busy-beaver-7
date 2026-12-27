(* RRBA7_2392.v — 30 machine-checked BB(7) RRBA proofs (shard 2392) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2392_00 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RG_1LF1LA_0RD0LC_0LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_01 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_0RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_02 : ~halts (TM_from_str "1RB---_0LC1RG_1RE1RD_1RC0LF_1LF0RB_0RC1LD_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE1LC_1RD1LA_0LG1RC_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_04 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LF_1LE1LA_0RF0LC_1LC0RG_0LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LB_0RB0LD_0RA0RF_1RG1RC_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1LD_1LB1RE_1RG0LF_0LB1LF_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LC1RD_0RA1LE_1RF0LD_1RG1RE_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LG1LC_0LF1RC_1RE1LB_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_09 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RE_1LF1LC_0LF1RC_1LG0LA_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_10 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RG_1LF0LB_0LC---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_11 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD---_0LE1RG_1LA1LE_0LD0RD_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1RF_1RE1LC_1RB0RG_0RA0RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1LB_1RE1LD_1LB0RG_0LG1RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_14 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE---_1RF0RB_1LG1RA_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_15 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_1RE0LF_0LG0LD_0LE1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_16 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG1LE_0RF0LB_0LA0RF_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LG_0LF0LD_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_0LG1RC_1RF1RA_1LA0RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF---_1RD0RA_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_20 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LE_0RA1LE_1LF1LA_1LG1RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_0RB1LE_1RF1LA_1LG1RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_22 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LA_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_23 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_24 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1RD_1LE0RB_1LF1LD_0RC0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_25 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1LA0RB_0RF1LA_1RD---_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_26 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_0LA---_0RF1LA_1LG0RB_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_27 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LB_1RF1RA_0LG1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_28 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LA_0RE0LG_1LA1RA_1LG1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2392_29 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LB_---0RE_0RA1RG_1RE0LG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
