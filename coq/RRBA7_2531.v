(* RRBA7_2531.v — 30 machine-checked BB(7) RRBA proofs (shard 2531) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2531_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1RB_0LE1LE_1RE0RA_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_01 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RC_0LE0LF_0RG0LA_0LB1LE_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LF_1LB0RC_0RG1LD_0LC0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_03 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RE1LD_0RA0LG_1LC1RB_0RF0RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_1RA1LA_1RF0LA_---1RE_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LG_1LA1LF_1LD0RB_0LC0RE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_06 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1LD_1LE1RG_1RF0LF_0LC0RD_0RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1RA0RF_0LA0LD_1RG0LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_08 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD---_1RE1RB_0RF0LG_0LG0RD_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_1RE0LG_1RF1RC_1LA1LD_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RE_1LD0LA_1LB1RB_0LA0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE1LC_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RD_1LE0RF_0LA0LF_0LB0LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_13 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE0RD_1RF0RC_1RC0LC_1LB0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LE0RD_1RG1LB_0RE1RA_0LA0LC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1RB1LB_0RB1RF_0LA0RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_16 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_17 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RF_0RE0RA_1LF0LE_0LG0LF_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_18 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1LC_1LE0RF_0RF0LE_1RA1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_19 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1LD_0RD0RE_1RB0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_20 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RG_1LE1LD_1RE0LF_1LG0LG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_21 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_1LE1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_22 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RD_1RA0LE_0LD1LF_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_23 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RF1RA_1RG0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_24 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RF1RA_1RG1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_25 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LG1LD_1LE1LF_1LA0RC_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_26 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LD1LB_1RE0RA_1RA0LF_0LG1LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_27 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RA_0LG1LE_---0LF_1RC1LC_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_28 : ~halts (TM_from_str "1RB1RD_1RC0RC_0RD1RA_1LE0LF_0LA0LD_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2531_29 : ~halts (TM_from_str "1RB1RD_1RC1LG_0RD1LC_1LE0RF_0LD---_1RB1RA_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
