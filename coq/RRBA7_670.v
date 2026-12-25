(* RRBA7_670.v — 30 machine-checked BB(7) RRBA proofs (shard 670) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_670_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1RE1RD_0RB1RE_1RE1LG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RB0LA_1RB0RA_1LG---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_02 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RC_1RG1LE_1LF0LC_0LA1LG_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_1LE1RD_0LA0LB_1LF0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1LE1RE_0RF0RB_---0RD_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_05 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LG_0RF0RE_1LC1RE_1RD0LC_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LF_1LA0RA_0LA0RB_1LC0LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_07 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA0LG_0LE1LF_1LD1RB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_08 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LB1LD_0RA1RE_1LB0RE_1RF1RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_09 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0RE1LE_1RA0LF_1RC0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_10 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LA0LD_1LE0RG_1RA0RE_1RD1RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE0LD_1RA1LC_0RG0RF_1LD1LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_12 : ~halts (TM_from_str "1RB0LE_0LC1LD_---1RD_1LA0LA_0RF0LB_1LE0RG_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_13 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1LA_---1RE_0RF1RE_1LB0LC_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_14 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD1LD_1LE0LA_1RA0LF_1LG0LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD---_1RB1RE_0RB1LF_0LE0LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_16 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_0RE1LF_---1RD_0LG1RA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_17 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RB0LB_0RE0LF_1RF---_1RG0RA_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD0RB_1LE1RC_0RF0LF_1LG1LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_19 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_0LG1LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_20 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LA_1LC0RE_1LF0RD_0LB0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_22 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RA1LF_1LA---_0LB1LG_1LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_23 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LC0RD_0LA0LE_0LF1RA_1LA---_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_24 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0RA_---0LE_0LF0LB_1RF0LG_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_25 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0RE---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_26 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD---_1LE0LE_0RG1LF_1LA0LD_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_27 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD0RD_1RE1LA_1LC1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_28 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_670_29 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RD_1RG0LE_1RD1LF_0LE0LG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
