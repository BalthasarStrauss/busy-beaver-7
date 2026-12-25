(* RRBA7_2120.v — 30 machine-checked BB(7) RRBA proofs (shard 2120) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2120_00 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LG1LD_1LE1LF_1RB---_0RA1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_0RD1RA_0RE1LB_0RF0RF_0RG---_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0LD_1LB1RG_1LF0RD_1RG---_0RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LE1RD_1RC1RA_0RD1LF_1LB1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0RA1RB_0LE0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_05 : ~halts (TM_from_str "1RB0RC_0LC1RB_0RA0LD_1RE1LF_1RA---_1LD1LG_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RE0LD_0RE1LC_1RA1RC_1LG1RG_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LG_1LC---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_0LF1RG_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LC_1LA1LG_1RF0RE_0LF1RB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1RE1RC_1LA1LB_---1LG_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_1LF1LE_1RC1LC_0LA1RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_12 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD1RC_---1LE_0RA0LB_0LG0LC_1RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LA1LD_1LE1LF_1RA0RA_1LG0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RA_1LA---_1RA0LF_1LB1LE_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RF_1RF0LE_0RB1LD_1RA1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_16 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD0RB_1LE0LC_---0LF_1RA0LG_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_17 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LF_1LE1RC_0RA0LB_0RA0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_18 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LG_1RE1LG_0LD1RF_1RA---_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_0RB0LG_1LC0RF_0LB1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_20 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RE0RF_0RG1LB_1RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA---_0RF1LA_1RF0RB_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_1LG1LF_0RC1LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_23 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RA_0RC0LE_---0LF_0RA1LB_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_24 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1LF_0LE0LF_0RG1LF_1RG1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_25 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LE1LD_1RA0LG_0LC1LF_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_26 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LE0LG_1LA1LF_1LD0LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_27 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RA1LD_1RE1LF_0RA1LB_0LG---_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_28 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RC_0LE1LG_1LB1RF_0RB---_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2120_29 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LD_1LB1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
