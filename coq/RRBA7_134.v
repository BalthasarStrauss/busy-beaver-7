(* RRBA7_134.v — 30 machine-checked BB(7) RRBA proofs (shard 134) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_134_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0RD_0LB1LE_0LD0RF_1RD---_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_01 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB1RG_0LF0LD_0LA0RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_02 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LF0RD_1RE---_1RF1RG_1LB1LA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_03 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE1RA_1LA0RE_0LF1RD_0LF1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LF1LA_0LG0LE_1RF1LA_0RG---_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_0RE0LC_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_0RE0LC_1RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_07 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LB_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1LF1LC_1LG0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RD_0LA0RD_1LF1LC_0LG0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_10 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RD_0LF1RE_1LA0RD_0LG1LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1LC_0LA0RA_0LD1LF_---0LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0RG_1RE1LC_1LA1RE_1LD1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_13 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LE1RD_1LC0RD_1LB0LA_---1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_14 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LD0LC_0RE0RA_0RF1RE_1LF0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_15 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RB1LB_1RE0LF_0RA0RA_0LG0LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_16 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0LG_0LF1LE_0RA0LC_1RG---_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_17 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RE1RA_1LB0LA_0RF0LF_1LG0RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_18 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD0RF_0RF1LE_1RA0LD_1RG---_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LE_0LF0LB_0LG1LE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_20 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RB1LB_1RA0LE_1LF0RA_1LG1RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_21 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD---_1LE0RA_0RC1LF_1RA0LE_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE---_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LB_0LA1RE_0RD0RA_0LF0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_24 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LB1LE_0RA0LF_1RA1RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_25 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_0LE1LB_0RF---_0LB1LF_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_26 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD1RA_1LE1RF_1RC0LD_0LB---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_27 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF0LG_1RC0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_28 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1LE_1LC1RD_0LG1LA_0LB1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_134_29 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD0RC_0LE0RB_---1LF_0LA0LC_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
