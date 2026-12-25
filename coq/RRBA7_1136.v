(* RRBA7_1136.v — 30 machine-checked BB(7) RRBA proofs (shard 1136) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1136_00 : ~halts (TM_from_str "1RB0LE_1LB1LC_1LA1LD_0RE0LC_1LD1RF_0RG0RA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RG1LF_1LG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1LD_0RE0LB_1RA0RF_---1RA_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_1LB1RD_1RF0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_04 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RG_0LC1LE_0LF1RG_1LG---_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD1RC_0RE1LB_1RA1LF_1LE---_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RB1LE_0RA1LF_0LG0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB0LD_1LE1LB_1RA0LA_0RG---_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1LE_0LC1LD_1LF0LC_0LG0LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_0RE0RC_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE0LA_---1LF_0RG0LF_1RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LF_0LE0LC_1RB0RB_0RG0LG_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_12 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE1RA_1LA0RE_0LF1RD_0LG0LB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD1LG_1LA1RD_0RG1LF_1LC0LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF0LD_1LE1LG_0LC0LE_0RA---_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_16 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RA_1RA0LE_0RB1LD_1LF1RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LD_0LB0RE_1RD1LF_0LE1RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_18 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_0LB1LB_1RF0RF_0LC0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RD_0RF0LE_0LD1LD_1RA0RF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_20 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE0LG_1RF0LB_1LC1RB_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_21 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1RC0LE_0RA0LG_1RA1RE_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF1LD_1LE0LG_0RF---_1RG0RD_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_23 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_0LE1LG_0RE0RF_1RA1RF_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_24 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LC1LB_1RA1RF_0LG---_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_25 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RA_0RC0LE_0LD0LF_1LG---_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_26 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0RE1LA_1LD1RF_0RB0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_27 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_1LE0RG_0RC1LF_0RA1LA_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_28 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1136_29 : ~halts (TM_from_str "1RB0LF_0RC1RE_0LD---_0RE1RD_1LA1RA_0LA1LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
