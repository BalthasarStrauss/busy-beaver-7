(* RRBA7_1240.v — 30 machine-checked BB(7) RRBA proofs (shard 1240) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1240_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_0LE0LD_0RF1LE_0RG0LG_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RC0LE_0RD0LD_1RB0LG_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RC0LE_0RD0LD_1RB0LG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_03 : ~halts (TM_from_str "1RB---_1RC0RE_0LC1LD_1RA0LE_1LF0RA_1RD0LG_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LE0LD_1RE0RC_0LB0RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_05 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RD0RD_0RE---_1LF1RE_0LC1LA_0LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0RG_1LA1RC_---0LF_1LA1RB_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RC_1LA1LC_0RG0LF_1RD0LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RG_1LF1LB_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_09 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_1LC1LF_0LG0RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_0LB0LD_1RG0RF_0LG---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1LE0RC_1LF0LG_1LC0RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_12 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RD_0LA1RF_0LB0RG_0LE---_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_13 : ~halts (TM_from_str "1RB0LE_1LC0LG_---0LD_1LE1RF_1RD1LB_1RG1RA_1LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LG_0LC0RB_1RA0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_0RB0LC_1RA0LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_16 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RG1RB_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE0RD_0RB1LA_1LD0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_18 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_1LE---_1LA1LD_1LG0LB_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_19 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RF_---1LE_1LB1LF_1RC0LA_0RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LE_1LF0LF_1LG0LC_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_21 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_22 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_1LG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_23 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_24 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1LB_0RA0LA_0RF---_1LG1RE_0LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_25 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE1LC_1RA0LG_1LB1RE_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_26 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LC0LE_0LF1LD_0RB1LF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_27 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RA1LE_0LC0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_28 : ~halts (TM_from_str "1RB1LC_1LA1RC_1LD0RE_1RC0LF_1LF1RC_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1240_29 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LA1RE_0LF0RC_1LG0LD_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
