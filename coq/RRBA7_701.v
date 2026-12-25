(* RRBA7_701.v — 30 machine-checked BB(7) RRBA proofs (shard 701) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_701_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1LA1LD_0RF1LE_1RF1RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RB_1LA1LG_1LF1LE_0LC0RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0LG_0RB1LD_1RC1LF_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_04 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_0RF---_1LE0LD_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RB1LA_0LE0LC_1RF0LG_0RG---_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_1LA1LE_0RB0LD_0LG0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_07 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE1RB_0RF0RG_0RC1RF_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_09 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LF_0RB1LE_1LG0LD_1LC1RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LD_1LE1LG_1LF0LB_1LA0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_11 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RB_1RE0LG_1RF0LG_0LG1LF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF0LB_1LG0LD_1RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_13 : ~halts (TM_from_str "1RB1LE_1LC1LD_---0RD_0LA1RE_1LB0RF_0RG1RF_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RD0LD_0RE1LF_0RA0LC_1LE0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_15 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LD_1RD0RE_1RF1LG_1RG1RA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_16 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1LD_1LC---_0RF0RA_0RG0RE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_17 : ~halts (TM_from_str "1RB0LB_1LB1LC_1LD0LG_1LE0RD_1RF0RD_1LG1RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_18 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_0RA---_0LG1LA_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_19 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RD0RD_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_20 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LC1RD_1LE1RD_---1LF_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_21 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LA0RD_1RE---_1LB1RD_0LG0RE_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RD_1RA0LE_1LC1LF_0RG0LA_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_0RD0RB_1LF1RE_1LC1LG_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_24 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD---_1RE1LG_1LB1RF_0LD0LG_0LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_25 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_1RC0LE_1RA1LB_1RA1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_26 : ~halts (TM_from_str "1RB0LE_0LC0RE_---1LD_1LE1RE_1RF0LB_1LG0RA_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_27 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RE1LD_0LE1LG_0RA0LA_1RA1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_28 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LG0LD_1LE1LF_1RE0RA_0RE0LC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_701_29 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
