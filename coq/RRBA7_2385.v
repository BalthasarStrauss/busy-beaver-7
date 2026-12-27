(* RRBA7_2385.v — 30 machine-checked BB(7) RRBA proofs (shard 2385) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2385_00 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LE1RD_1LA1LD_0RF1LC_0RC0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_1RA1LC_0LF0RB_---1RD_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_0LB0LG_1RA1RF_1LG---_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_0LE1LD_1LA1RG_0RG1LA_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_04 : ~halts (TM_from_str "1RB0RD_0LB0LC_1RD0LF_1RE1RC_1RA1RG_0RE1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_05 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LB1LA_0LG0RE_---1RF_0RB1RA_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_06 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1RF_0RF1LA_0LC1LC_1LD1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_07 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD1LD_0LE0RE_1RA0LA_0LG---_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_08 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RE0RD_1RC1LB_1LG1LF_0LC---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_09 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RF_0RA0LE_0LC0LF_1RC1RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RG_1LA0LD_1RF0LG_0RB---_0LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RF1RE_0LF0RC_0LA1LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_1LF1LA_0LG---_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LG0LE_0LF1LA_1RD---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_14 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RF_0LA1RA_0LB0LC_1RG---_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_15 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LA1RD_0RE0RD_0LF0LB_0LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_16 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RG_1LE0LA_---1LD_0LA1LB_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_17 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LA1LC_0LB1RE_1RF0RG_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_0LB1LB_0RF1RF_0LG0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LF_1LE0RA_0RC0LE_0LC1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_20 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LE1RD_1LG0RC_0LF0LB_1LA0LC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0RD0RA_1RG0RF_---1RA_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_22 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RA_0LF0LE_1RB0LD_0RF1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_23 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_24 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LD0LB_0RE0LG_0RA1RD_1RE---_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_25 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LE_1LC1LA_0LD0LF_0RA1LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_26 : ~halts (TM_from_str "1RB---_0LC1RD_1LD0LC_0RE0RG_0RF1RE_1LF0LC_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_27 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RA_1LE1RG_0LF0LC_1LG1RA_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_28 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_0LE1LD_0RF0RA_0LB1RG_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2385_29 : ~halts (TM_from_str "1RB---_1LC1LB_0RE0LD_0RC1LF_1RB1RE_1LA0LG_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
