(* RRBA7_2553.v — 30 machine-checked BB(7) RRBA proofs (shard 2553) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2553_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_0LG0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA1RG_0RB1LF_1LB0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RD_1LA1RA_0LG1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_0RE---_1RF1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_04 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1LA_1LD1RE_0RG1RC_---1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_05 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0RE0LB_1LE1RF_0RG1LD_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_06 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0RE1LA_1LE1RF_0RG1LD_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_07 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RG0RD_0LC1RE_1LA1RD_1RF0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF1RG_0RE1LA_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RE_1RG0LC_1LF0RF_0RD1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_10 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0LD_1LE1RG_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1LE1RG_1LA1RA_---1LC_0RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_12 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1RA_1LE0RA_1LB1RF_1RE0LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD1LA_0RE1RD_1LF1RA_0LE1LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_14 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RF_1LE1LB_0LA0LB_---0RG_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_15 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB0RG_1RB0LE_0RF1LD_1RA---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_16 : ~halts (TM_from_str "1RB0RC_1LA1LF_1RF1LD_0LE0LB_1RC---_1LB1RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_17 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_1RF0RB_1LC---_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_18 : ~halts (TM_from_str "1RB0RE_0LC---_0RG1LD_1RE0LC_1RF1RD_0LF1RG_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_19 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD---_1LE0LG_1RF1LD_1RA1RA_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_20 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RG1RD_1RA0LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_21 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RB0LD_1LA1LC_1RF1RG_1RC0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB1LD_1RE0LC_1RF1RD_1LE0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_23 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD1RF_1LE0RE_0RC1LC_1RA0LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_24 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_25 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_26 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LD_1RE1LE_1LC0RA_0LB0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_27 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0RE_1LE1RB_0RF0LB_0LD1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_28 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2553_29 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LE_1LC0RA_0LG1LF_1LC0LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
