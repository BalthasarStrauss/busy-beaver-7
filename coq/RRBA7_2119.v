(* RRBA7_2119.v — 30 machine-checked BB(7) RRBA proofs (shard 2119) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2119_00 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0LB_1RE---_1LA1RG_0RG0LC_0LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LD_0RE0RG_1LA1RE_0LC0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD1RA_1LD0LE_---1LF_0RB0LA_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RF1LD_0LE1LF_1RA0LB_0LG0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_05 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD---_0LE0LF_0RB1LD_0RF1LG_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_0LE0LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_1RE0LA_0LF0RE_1RA---_0LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE0RG_1LF1RF_1RG1LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_09 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_1RC1LF_0LG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_10 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RA0LD_1LE1LA_1RF0RF_1RC1RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RD1RC_1LE0LC_1LC1LF_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RD_0RG0LF_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_---1RC_1LA1RA_1RB1LG_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_0RE0LG_1RA---_1RF0RD_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_15 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RC0LE_0RD0LD_1RB---_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_16 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---0RA_0LA1LG_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_17 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RF1LD_0LE0LD_0LC0RG_0RA---_1RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_18 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RC1RD_---0LA_0RF0LD_1LG1RF_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_19 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1LA1LD_0LA1RF_1LC1RE_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_1LD1RE_0LF1RB_0LA1LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_21 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD1LE_---0RE_1RF1RG_1LA1LB_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_22 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RD_0RF---_1RG1RB_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_23 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_1LG1LB_0RB0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_24 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0LF_0RE0LD_1RA0RG_---1LC_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_25 : ~halts (TM_from_str "1RB1RC_1RC0LC_0LD1RA_1RF1LE_1LB0RF_1LD1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_26 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LG_---0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_27 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_1RE1LE_1RB0LF_0RC0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_28 : ~halts (TM_from_str "1RB---_0RC0LE_1LB0RD_1LE1RD_1LF1LG_1LC1LD_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2119_29 : ~halts (TM_from_str "1RB0LC_1LB0RC_1LG0RD_1LE1RD_1LF0LC_1LA0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
