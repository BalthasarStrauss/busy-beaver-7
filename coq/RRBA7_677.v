(* RRBA7_677.v — 30 machine-checked BB(7) RRBA proofs (shard 677) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_677_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RD0LB_---1RA_1LF0RD_1LG0LF_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_01 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LG_1LE1LC_1RF0LC_0RD1RA_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1RC_1LA0LA_0RF0LD_0RC1RF_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_03 : ~halts (TM_from_str "1RB1RF_1LC---_0LE1RD_1LE0RC_0LA1RF_0LG1RA_1LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0LF1RF_0RG1LB_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RD_1RF0LE_0LG0RF_1LA0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB0RC_1LE1RF_0LB1RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_07 : ~halts (TM_from_str "1RB1LD_0LC0LA_---0LD_1RE0RG_0RF1LB_1LE1RF_0RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_09 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RG1LD_1LA0LE_1LF0RE_0LC0RF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_10 : ~halts (TM_from_str "1RB---_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0LC_0RF1RB_1LB0RB_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_0LB1LG_1RB0RF_1LE0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_13 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE0LE_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_1LF1LC_0RA---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_15 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1LG1RC_0LF---_0RF1RD_0LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_16 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0RF_1RF0LE_---0LF_1LA1LG_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_17 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0RE1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_18 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1RC1LE_0LA0LF_0LG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_19 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD1LE_0LA0LC_0RB0LF_1LG1RF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_20 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LB1RC_1LC1LE_1LG0LF_1RB1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_21 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_0LE0RF_1RF1LC_0RA---_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_0LE1LF_1LF---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_25 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RD0RA_0RD0LF_1LG0LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_26 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0LD1RE_0RF---_0LF0LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_27 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD1RF_1LA1LE_1LG0LD_1LD0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_28 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RA_---1LE_0RF0LA_1RG1RE_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_677_29 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RE_1LC1RG_0RA1LF_0LG0RE_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
