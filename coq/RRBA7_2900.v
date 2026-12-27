(* RRBA7_2900.v — 30 machine-checked BB(7) RRBA proofs (shard 2900) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2900_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG0LD_1RE1LB_0RA0RF_0LB0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_0RB0LD_0LF0RF_1LG1RF_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LB1RD_0RA1LE_1RF0LD_1RG1RE_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RF_1LA1RE_0RC0RG_1LD0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0LE_0LE1LD_---0LF_1RG1LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_05 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LF_0RE0LD_1RF0RA_0RG1LC_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_07 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1LF_1RE---_1RA1RG_1LB1LA_0LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RE_1LE1LF_0LA0RB_1LD---_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_09 : ~halts (TM_from_str "1RB0RC_1LB1LC_0RD1LF_---1RE_0RF1RA_0LA0LG_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LC_1RA1RD_0RF1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_11 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD---_1LD0LE_1LF0LE_0RG0RA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_12 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1RG_0LA1RE_0LF1RA_1LG1LF_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_13 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LG_0RE0LD_1RF1LE_0RC0RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_14 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1LC_1RE0LE_1RA1LF_0LA0RB_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_15 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LC_0RB0LE_0RD1LF_0LA0LG_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_16 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RB1LD_0LC---_1LF0RF_1RG1LG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_1LA0RC_1LF0LG_1RD0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_18 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1LA1RG_1LB0RF_0LD---_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_19 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RB_1RE0LA_1LD1RA_1LA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_20 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0RD_1LB1RE_0LA0RC_1LE0RG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE0LA_0RF1LG_---1RC_0LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_22 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LD0RD_0RE1RG_1LF1LC_1LA---_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LF_1RG0RF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_0LF1RE_1LA1RB_1LG---_1LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_25 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RF_0LA1LE_0LC0LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_26 : ~halts (TM_from_str "1RB1RC_0LC1LE_0LF1RD_1LB0RA_1RD1LD_0RE1LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_27 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LF0LD_1LE1LC_1RA0RA_0LD0LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_28 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LD_1RE1LE_1LC0RF_1RB0RG_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2900_29 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RE_0LB1LB_1RG1RF_1LG0RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
