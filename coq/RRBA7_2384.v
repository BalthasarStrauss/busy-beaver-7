(* RRBA7_2384.v — 30 machine-checked BB(7) RRBA proofs (shard 2384) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2384_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1LF_1RE---_0RF1LA_0RG1LC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_01 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LA_1LG0RE_1LF1RE_0RC1RF_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1LE1LD_1RE1RA_0RE1LF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD0RC_0RE1RA_1LF0LG_1LE---_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD0RC_1RA1LE_0LG1LB_---1LE_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_05 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1LA_1RE1LF_1RF0RE_0LD0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_06 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA---_1LE1LA_1RF1LG_1RG0RF_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_07 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RA_1LE---_1LD1LF_1RG0LG_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_08 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RA_1LE---_1LE1LF_1RG0LG_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_09 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RF_1LE1RG_0LG1LB_0RA1LE_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1LB0LC_1RB0LD_1RC1RG_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD---_1RE0LF_1LB0RF_1LG0LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_12 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RA1RE_1LF1LA_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_13 : ~halts (TM_from_str "1RB0RB_0LC0RE_---1LD_1LA1LF_1RF1RE_1RA0LG_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_14 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RE_1LC1LB_1RF1RG_0RA0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_15 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RD_1LE1RC_1LB0LE_1LC1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_16 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC---_0RG0LF_0LE1LA_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_17 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RE0LD_1LC1LG_1LA0RF_1LB1RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_18 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_0LE0LA_1RF1LD_1RD0RF_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_19 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RF1RB_1LE0RB_1LF1LD_1RE0LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_20 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RG_1LE0LD_1RE0RF_1LE1RA_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_21 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1LD1RF_---0RA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---1LG_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_23 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LD0LC_0RB0RE_---1RA_1LG1RA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_24 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_0RE0RD_0LF0RA_1LC1LG_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_25 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LB0LG_1RB0RA_0LF1RC_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_26 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE0LD_1LB1RD_1RE0RF_0RA---_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_27 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1LD1RF_0RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_28 : ~halts (TM_from_str "1RB0LF_0LC---_1RF0LD_1LE0LC_1LC1LG_1RG0RA_0RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2384_29 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD1RB_0LE1LE_1RE0RA_0RG---_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
