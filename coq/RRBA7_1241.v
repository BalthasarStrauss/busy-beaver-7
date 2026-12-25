(* RRBA7_1241.v — 30 machine-checked BB(7) RRBA proofs (shard 1241) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1241_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_1RA0RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_0RC0LB_1LF0LE_0LD0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_02 : ~halts (TM_from_str "1RB1RE_0LC---_1LC0LD_1LE0LD_0RF0RG_0RC1RF_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA1LD_1LB1LG_1RA0LF_0RA1LF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_04 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_05 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_0LE1LG_1LF0LB_1RG1RF_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1LC_0RF0LB_0RD---_1RG0LG_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_07 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA1RD_0RB0RC_1LF0LA_---1LG_0LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_08 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_0LC1LF_0LG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG1LE_0RF0LB_0LA1RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_10 : ~halts (TM_from_str "1RB0LD_1LB1RC_1LA0RC_1RE1LE_1LC0LF_0LG0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LG_---0LA_1LA0RF_0RA0RB_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0RB_0LD1LF_0LG---_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LC1LA_1RB0LE_0RB1LE_1LA0LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_---1LC_1RA0RB_1RG1LB_0LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_15 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_16 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_0LB0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_17 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD0LD_1LE1LC_1RA1RE_---1LG_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_18 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RD1LB_1LE1LG_1LA0LD_1LD1RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_19 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF1LD_1RB---_0RB1LE_1LG1LA_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1RC_1RG0LE_1LB1LF_1LB1LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_21 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_1RE1LE_0LA0LF_1LB1LG_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_22 : ~halts (TM_from_str "1RB0RC_0LC1RG_0LF1RD_0RE0LC_1LF1RA_1LD0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_23 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_0RF0RB_0LD---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_24 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_25 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF1RG_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_26 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_27 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0RD_0RE1LA_1LB1RE_1LG0LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_28 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1241_29 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0RE_1RC0LB_1LB1RC_---0LG_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
