(* RRBA7_1769.v — 30 machine-checked BB(7) RRBA proofs (shard 1769) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1769_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LF1RA_0RG1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1RF_1LE0LD_0RC1LF_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0RD_1LE1RD_0LA1LF_1RG1LB_1LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE0LG_1LF1LA_0RB0RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RE1RG_0RF1LB_0RD1LC_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_05 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_1LA---_0LG0RG_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC0LA_0RE1LD_0LB1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RG_1RA1LE_1LC0RB_0LB---_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_1LA0RB_1LC1LA_1LE0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LD_1RG1RB_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1RE0LA_1LA1RB_0RF1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_12 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LA1LD_0RE0LC_---1RF_0RG0RA_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_13 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RB0LE_0RD0LD_1RB---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RF_0RC1LE_1LD0LD_1LD0RB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_15 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_0LG1LB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_16 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_1RE0LF_0LA1LB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_17 : ~halts (TM_from_str "1RB0RC_0LC0RB_1RA0RD_0LE0LF_1LC---_1LG1LA_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_18 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LB_1LE0RD_1LF1LC_0LE0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_19 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LB_1RC0LF_0LC1RB_1RA1LF_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_20 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LA0RD_0RE1RD_1LE0LF_0LA1LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA0LD_1LC0LB_1RB0RF_1RC0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_22 : ~halts (TM_from_str "1RB1LB_1RC0LC_0LD1RD_0RF1LE_1LG1LA_1LG0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_23 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LA1RC_1LE0LA_1LF0LG_1LC---_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_24 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0LD_1LE---_1LA1LB_1RE0RA_0RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_25 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RG_1RA0LE_---1LF_1LG1LB_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_26 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1LB1LF_1RC---_1LG0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_27 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF1LC_---0RA_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_28 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RD_0RF0LE_0LA1LF_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1769_29 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RF1LD_1RA0LE_0RC1RB_0RG0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
