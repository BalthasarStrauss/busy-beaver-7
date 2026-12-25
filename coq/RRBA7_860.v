(* RRBA7_860.v — 30 machine-checked BB(7) RRBA proofs (shard 860) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_860_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1RG_0RF1LE_0RA1LA_1RD0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA---_0RG0LG_0LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_02 : ~halts (TM_from_str "1RB1LC_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_03 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LG0LD_0LE---_0RE1RF_1LG1RB_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_0LB0RA_---1LC_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE1RG_1RA1RF_0LA---_1RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_1LD0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RC1LD_1LE1LG_0LF---_1RG0RG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LB_1RF1RE_1RA---_0LG0RA_0RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_0LD0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LB_1RA0RA_1LF1RE_---1LC_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_11 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD---_1LA1LB_1LE1LF_0LG0LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0RF_1RE0LE_0LA1RA_0RD1RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1RE_1RG0LF_1LC1LB_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_14 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD1RG_0LA1LB_1LF1RF_1RA0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_1LG0RA_0RE---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_16 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LA_0LD0RF_0RA1RC_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD0LB_1LA1RA_1RF0LA_0LG0RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_18 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LA0RD_1RE1RD_1LF1RC_---0LB_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_19 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RA_1LE---_1RA1RF_0RE1LG_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_20 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE0RB_0LF---_1LG0LA_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_21 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LA1LB_1RF1RG_1RB0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_1LF0RC_---0RG_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_23 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_0LG1RG_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_24 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0LB_1RE1RC_1LC1LF_1LG1LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_25 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LA_1LF0LD_0RB1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_26 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RA0LD_0RD1RE_1LA0RF_1LG0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_27 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD0LD_0LE1RC_---1LF_1LA0RB_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_28 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LG_1RE0RA_1LF1RC_0RB0LC_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_860_29 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RC_0LE1LF_0RB1LF_0LA1LA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
