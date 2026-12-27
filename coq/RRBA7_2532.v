(* RRBA7_2532.v — 30 machine-checked BB(7) RRBA proofs (shard 2532) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2532_00 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RD0RA_1RF0RA_1LA0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_01 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_0LE0LG_1LB0RF_0RA1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_---0LD_1LE1RF_1LF0RG_1RA0LG_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_03 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RB1LB_1RA0LF_1RD0RA_0LG1LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA1LD_1LE0LC_0RF0RG_---1LB_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_1LG0RA_1RE---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_06 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA1LD_1LE0LC_1LC0RD_---0RG_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RA_1LE0LG_0RB1LF_1RA0LE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_08 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RD1LD_1LE0RA_0LF1LC_1LB---_0RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_09 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LG0LD_0LE---_1RF1LB_1LG0RA_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LA0LD_1LE1LG_1LA---_0LB0RF_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_1LB0RA_---1LC_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_12 : ~halts (TM_from_str "1RB---_0LC0LF_1RC0RD_1LE1RG_0LB0RG_1RE1LE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_13 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RB0LF_0RC1LG_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_14 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB0RF_1LF0RB_1LC1LE_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_15 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RE_1LC0RG_1RC0LF_0RA1LE_1LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_16 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1RD_0RF0RB_1RD0LC_1RD0RG_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RC0LG_0LC0LF_0RA0RC_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_18 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LC_1LB0RE_0RF1RD_1LF1LG_0LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1LB0LC_1RF1RA_0LG0RB_0RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LC0LD_0LE1LD_0LF0RB_0RG0RA_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_21 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_22 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_23 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_0RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_24 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LG_0RG0RB_1LF0RF_0RD0LC_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_25 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LE1LE_1RC1LC_1RB0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_26 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_0RA0RF_0RF1RC_0LB1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_27 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RE_1LE0RA_0LC1LB_---0LG_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_28 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_1LE1LF_1RF1RG_0LE0RB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2532_29 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LD1LB_1LA0RF_1RA0LA_0RG1LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
