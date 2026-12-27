(* RRBA7_2538.v — 30 machine-checked BB(7) RRBA proofs (shard 2538) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2538_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_1RG0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RF_0RE1LA_1RE0RB_1RG1LD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF1LC_---0RB_0RE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB1RA_1RE1LF_1LF---_0RG0LA_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_1LF1LG_---1RG_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_1RC0LG_1LF0LF_0RA0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_1RC0LG_1LF1RB_0RA0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1LA0RC_0RF0RC_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_1LG1RA_0RF1LA_1RF0RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_09 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RA1LB_0RE1RG_1RF1RG_1LA0LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RG_1LE0LE_0LF1LC_1RF1RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_11 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD1RF_0LE1RG_0RA1LF_1RC0LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_1RE1RC_1LA1RA_---1LG_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_13 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD0RD_1RA1RE_1RD1LA_---1LB_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1LA_1LE1RG_1LA1RA_---1LC_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RE_1RG1LE_1LE1RF_0RD1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RE_0LE---_1LE0LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_0LE---_0RC1LB_1LB1LE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RA_1LE1RG_1LA1RA_0RD1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_---1LD_0LE1LF_0RF0RA_1LG0LB_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_20 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1RF_1LE---_1LA0LD_0RB0LE_0LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_21 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LA0RF_0LA1LF_0LE0LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0RE0RB_1RF---_1RC1RE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_23 : ~halts (TM_from_str "1RB0LG_1LC1LE_---0LD_1LA1LE_1LD0RF_0LB1RE_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD---_1LE0RE_0RF1LF_1LD1RA_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_25 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD---_1LE1RA_1LF0RF_0RD1LD_0LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_26 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RE0LD_1RC1LF_0RG1RB_1LB0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_27 : ~halts (TM_from_str "1RB0RB_1RC1LC_1LD1RE_1LE1LC_0LF0LA_0RA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_28 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD1LG_1LE1LC_1RA0LF_---0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2538_29 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LE_1RE1RA_1LF1LD_1LG0RC_1RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
