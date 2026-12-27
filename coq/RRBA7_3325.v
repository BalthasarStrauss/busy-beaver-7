(* RRBA7_3325.v — 30 machine-checked BB(7) RRBA proofs (shard 3325) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3325_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RF_0LE1RG_1LD1RB_1LF1LA_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_01 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0RC_0RE1RA_1LE0LF_1LC0LF_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_0LE0LF_---1LA_0RA1RG_1LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LE_0LE0LC_1LF0RG_0LA0RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RB_0LB0LE_1LA0RF_1LC---_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD---_0LE1LD_1LF0LD_1LA1LG_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF0LD_0LE1LE_0RC1LD_0RB0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_07 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RD_1LB1RA_1RG0LF_0RB1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LE_1LF0LE_1LA1LD_1RE0LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_09 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB0LF_0LD---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_10 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0LE0LD_1RE0RA_0LD0RG_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LD_0RE0LF_1LD1RA_1RG1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA0LD_1LE1LG_0RF0RE_0RA0LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_13 : ~halts (TM_from_str "1RB0RA_0LC1RB_0RA1LD_1LE0LE_0LF1LG_1RF1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_14 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LB_0LE1LD_0RA1LF_0LD---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_15 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RE0RA_1RF0RA_1LA0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_16 : ~halts (TM_from_str "1RB1RF_1LC1LA_---1LD_0LE1LG_1RA0LG_0RD0RA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_17 : ~halts (TM_from_str "1RB---_0LC0LA_0RE0LD_1LE0RG_0RF0LB_1RG1RD_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF0RG_1LA0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_19 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_1LE0RB_1LF1LD_1RE1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_20 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD1RF_0LE0LF_1RC1LC_1LE1LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_21 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LE_1RA0RB_1LC1LD_1RG0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_22 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RA_1LC1RE_0RF0LF_---0LG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_23 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RF0LD_1LE1LD_1LB0RG_---1RA_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LC_1LE1LC_0RF0RB_0LC1RE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_25 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1LD_1LE1LF_1RD0LG_1LD0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_26 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RF_1LC1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_27 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_1RG0RB_1LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_28 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE1RF_0RD1LA_1RG0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3325_29 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE0RG_1LA0LC_1LD0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
