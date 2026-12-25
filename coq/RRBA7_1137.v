(* RRBA7_1137.v — 30 machine-checked BB(7) RRBA proofs (shard 1137) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1137_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_0LD1RD_0RE---_1LA1RA_0LA1LG_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0LB0RE_1LA1RA_0RD1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1RB_1RC1RA_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RB0LD_0RE1LA_1RC0LC_1RB1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RE_---0LC_1LF0RF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_05 : ~halts (TM_from_str "1RB0LG_0LC0LB_0RD1LA_0RE1RD_1RF---_1LB1LD_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_1RF0LE_---1LF_1RG0RG_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_07 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LG_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_09 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LA0LB_1LF1RC_---1LG_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_10 : ~halts (TM_from_str "1RB0RD_1LC0LA_---1LD_1RE0LG_0LC0RF_1RA1LF_0LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_11 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RA1RD_0RG0LE_1LB1LE_---0RC_0LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1RE0LG_1RA1RA_1RE---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RG_0LE0LD_1LF0LB_0RA---_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_0LF1RB_0LF0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LB1RE_0RB1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RB_0LG1RE_1LA0RF_0RG0RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_18 : ~halts (TM_from_str "1RB1LD_0LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_19 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_1RF0LE_0RA1LD_1RG1RD_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_20 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RG_1LE1LB_0LF1LF_1LG0LA_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1RD_1LB0RD_1LD0LF_1LG1RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LD_1LE1LA_0LC0RF_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LA0RG_1LF0LF_1RD0LD_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1LA0RC_0RF1LA_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_25 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_---0RB_1RB1LF_1LG0LA_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_26 : ~halts (TM_from_str "1RB0RD_0LC1LG_---1RD_0RE1LB_1RF0LD_1LD1RE_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_27 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1LE_0LA0LC_0RB0LF_1LG1RF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_28 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LC_0RD0RA_1RA0LF_1LE---_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1137_29 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
