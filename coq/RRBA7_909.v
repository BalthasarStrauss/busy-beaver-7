(* RRBA7_909.v — 30 machine-checked BB(7) RRBA proofs (shard 909) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_909_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_0RE0RD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_01 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RE1LD_1LB1LG_0RF1LE_---1RB_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA0LD_1RE1LG_0RF---_1RB1RF_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_03 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_1RG1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_04 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD0RA_1LD0LE_0LF---_1LB0RD_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_05 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD1RA_1LA0LE_---1LF_0LG1LD_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_06 : ~halts (TM_from_str "1RB1RE_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_07 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0RA_1LE---_1LF1RC_1RA1LG_0RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LE0RD_0LC1LF_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_09 : ~halts (TM_from_str "1RB---_0LC0RA_1RE0LD_1LE0LB_0RF0RB_1RG0RG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LA_1LE0RB_0RD1LF_1RD0LG_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_11 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RD_1LE1RD_1RG1LF_0LA1LB_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RB0LE_0RD0LD_1RB0LG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_13 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RC1RD_1LE1RF_---1LF_1LA0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_14 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_1LE1LF_0RF---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_15 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LC0LD_0LA1RA_0RB0LF_---1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RF_1LE1LD_0RB0LB_0LD1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_17 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LD0RD_0RE0LB_0LF1RF_1RC0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_18 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1RD_0RE---_1LA1RA_0LD1LG_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LF_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LA_0LA1RE_1LF1RE_0RG1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_21 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LG_1LE0RD_1LF1LC_0LE0LA_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_22 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_23 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RB_1LE1LF_0LD0LA_0RA---_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_24 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RC1LA_1RF0LE_1RA0LC_0LG1LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_25 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_1RC0LC_1RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_26 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_1LF1LB_1RB0LG_---0LA_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_27 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD1LA_1RE0RF_1LA0RG_1RC0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_28 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_0LG1RC_0RB0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_909_29 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
