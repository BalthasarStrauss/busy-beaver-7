(* RRBA7_1380.v — 30 machine-checked BB(7) RRBA proofs (shard 1380) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1380_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_0LF0RB_1RA1RF_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_0RE---_1LG1LA_0RB0RF_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RF_0RA0LE_1LF1LC_1RD0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_03 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RG_0RE1RE_1LE0LF_0LA0LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_04 : ~halts (TM_from_str "1RB0RE_1LC---_1LG0LD_0RE0LG_1RF0LA_0RC0RF_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA---_0LC0LG_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_06 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RA_1RE0LC_1LF0RG_0LA0LF_0LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_0LF1LD_1LE---_0LC0RA_1RF1LE_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_08 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RC_1RC1LE_0LA0LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LD_1LA1LF_0RE1RA_0LD0LC_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0LD_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_11 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0RG_1LE1LF_1LC0RE_0LA0LD_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_12 : ~halts (TM_from_str "1RB1LD_0LC0RA_0LE1RD_0RE---_1LF1LA_0LG0RG_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LB_1LA1RD_1LC1LF_1RC0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD1RA_1RE0RB_0LA0LF_0RC0LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_15 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LE_0LC1RB_1LA0LD_1LC0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_16 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_1LA0LE_0RF0LD_1RA0RD_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_17 : ~halts (TM_from_str "1RB1RE_1LC1LF_---1LD_0RE1LB_1RA0LD_0LG1LE_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LE0LD_1LB0RG_0RA---_1RA0RD_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RE0LD_0LE0LC_1RA1LE_0RG1RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_20 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1LE1RC_1RF---_0RF0RG_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_21 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LC_0RE1LG_0RA1RE_0LC0RD_1RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_22 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD0RF_1LE1LB_1RB1RA_---1RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_23 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA0LD_1LE0RD_1LF---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_24 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RF_1LE1LF_1RC0RA_1LG1RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_25 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LA_1RE0RF_1RA0LC_1RE1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_26 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_0LF1RA_---1LG_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_27 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LF_1LD0LA_1RB1LE_0RC1LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_28 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD1RC_0RB1LE_0LA0LD_0RB0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1380_29 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_1LE0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
