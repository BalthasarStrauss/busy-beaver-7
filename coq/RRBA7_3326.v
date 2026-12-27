(* RRBA7_3326.v — 30 machine-checked BB(7) RRBA proofs (shard 3326) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3326_00 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD1RA_1LE---_0RG0LA_0LB0LD_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_1LE1LA_0LA1LD_0LD1RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE0LB_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE0LD_0LC0LG_1RA0RD_0RA---_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RB0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LB1LA_1RA1LG_0RG1LB_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LA1LE_0RF0LB_---1RG_0RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA0RD_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_08 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LG_1RG0RE_0LF1RA_1LC1LD_1LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE1LE_0LB1RF_1RG---_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_10 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LC0RB_1LG1LD_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD1RF_1LE1LE_0RC1LA_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1LB1RE_0LF1RB_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD1LC_1LA1LE_0RB0RF_1RB0LC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_14 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0LG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RE1LD_1RA0LC_1RB---_0LE1RG_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_16 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RF0LD_0LE1LF_0RB---_0RA0LG_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_1LE0RB_0RC1LA_1LE0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RB_1LF---_0RC1LA_1LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0RD_1LE0LE_1RG1LF_1RA1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_20 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE0LC_1RB1RD_0LA1RG_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE---_0LF1LA_1LG1RG_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA1RG_0RB0LF_1LG0RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LB0RA_1LF1LC_1RF0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_24 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RB_1RE0LG_1RF1RC_1LA---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_25 : ~halts (TM_from_str "1RB1RC_0RC0LD_0RD0RF_1LE1RA_0LD1LA_0RB0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_26 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE1LC_1LG1LA_0LE1RC_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_27 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LB0LF_1RG1RB_0RE0RD_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_28 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RG_0LE1LA_1RF0LF_0RE0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3326_29 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LB---_1LF1RD_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
