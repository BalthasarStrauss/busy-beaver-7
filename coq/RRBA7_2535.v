(* RRBA7_2535.v — 30 machine-checked BB(7) RRBA proofs (shard 2535) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2535_00 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LE1LD_1LC0RB_0LF1RE_0RA1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_01 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_02 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1RA1RE_0LF1RB_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RF1LA_0RG1RE_0LF0RC_0LA1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_04 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0RB1RE_0LF0RC_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RC1RE_0LF1RB_0LA1LF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RA1LA_---0RE_1RF0LC_1LG1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_07 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LG_1RE0RC_1LF0LD_---0LA_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_08 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---0RE_0RF0LA_1RG1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_09 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD1RG_1LE0RE_0RF0LA_---1RA_0LG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RB_0LB0LB_1LC1RF_1LG0RE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_11 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LE_1LE0RA_0RB0LA_1RG1RD_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0RF_1RE0LE_0LA1RA_0RD1RF_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC2 mir=False *)
Lemma rrba_2535_13 : ~halts (TM_from_str "1RB1LC_1LB1LA_0LD1LE_1RE0LF_0RE0RA_0LG0LC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_14 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG0LE_1LB0LF_0LD---_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_15 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1RB_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_16 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0LF_1RC1RB_0LG0LF_0RB0LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_17 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1LB_1LE1RA_1LF0RG_1RD0LC_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_18 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_0RE0LG_0LC0RA_0LA0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_19 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD1RA_1LE0RB_0LA0LF_0RC0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_20 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_0LE0RB_1LA1RC_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_21 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1LD_0LA1LC_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_22 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LB0RD_1RE1LA_1LC1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_23 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_1RG0LE_1LB0LF_1LD---_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_1LG1LC_0LA0LB_---0LD_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_25 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RA_1LE1RG_0RF0LA_---0RG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_26 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0LF_1RE0LF_1LC0RB_1LG1LD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_27 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RE1LD_0LB0LD_0RF---_1RG0RC_1LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_28 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2535_29 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_0LA1LE_0LC1LB_0RG1LC_0RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
