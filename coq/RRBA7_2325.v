(* RRBA7_2325.v — 30 machine-checked BB(7) RRBA proofs (shard 2325) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2325_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RD_1RC1RA_0LF1LF_0RA1LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_0LE1LG_1RC0LD_1RA0RE_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_02 : ~halts (TM_from_str "1RB0LC_0RC0LA_0LD1RB_1RE0LE_0RF0LG_1LC0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_0RD0RE_1LE0LA_0RG1LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_04 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LC_0RE0RF_1LC1RD_1LA1RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LC_1RG1RF_1LA1RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_06 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1LG_1RE0LC_1RF0RD_1LB0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_1RE0LF_0LD1LE_0RA0LG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_08 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_0LD1LE_1LF0LD_1LG1LB_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LG_1RB---_0LF1RC_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_10 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RE0RD_1RC1LB_1LG1LF_1RD---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LF0LD_1RA1LG_1RC0RG_---0RA_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RG_0LE---_1LA0LD_0LE1LG_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_13 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD0LB_1LB1RE_1LF1RG_---1LD_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RG_1LE0RB_1LF1LC_1RA0LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_15 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD---_0LE1RF_1RA1LA_0LG0RD_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_16 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_1LA0RF_1RD0LD_1RE1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC1RD_0RB1LE_0LA0LF_1LA---_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF0LD_1RD0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_19 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RC_1LB0LE_0LF1LA_1RA0LG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_20 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1RF0LE_0LD0LB_1RF1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RB_1LF0LE_0RA0LC_0RC0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_1LF1LE_1LG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_23 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LE1LD_0LC0RG_0RB0LG_1RD1RA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_24 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD1LD_1RA1LA_1RG1RF_0LG0RC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_25 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD1RA_1LE0RB_0LA0LF_0RC0LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_26 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1RB0LC_0RF---_0LF0LG_1LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_27 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RA0LD_0RC1LE_0LF0LG_0LA---_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_28 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RE_0LE0LF_1LA0RD_1LC1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2325_29 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_0LE1LD_---0LF_1RG1LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
