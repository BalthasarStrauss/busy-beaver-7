(* RRBA7_2554.v — 30 machine-checked BB(7) RRBA proofs (shard 2554) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2554_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LD1LC_1LE0RF_1LA0LA_1LD1RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1LD_0LE1LB_0RE0RF_1RE1RC_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1LF1LE_1RC1LC_0LA0LB_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_03 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE0RD_1LE1LA_1LA1LG_0RG1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_04 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_0LA1RE_0LF1RB_1RA1LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_0LF1RE_0LF1RB_1RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF0LG_1RA1LG_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0LA1RE_0LF0LG_1RA1LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LA1RE_0LF1RB_1LG1LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LC1RE_0LC1RB_0LG0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0RA1RE_0LF0RC_0RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_1LB1RE_0LF1RB_0LA1LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_13 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LD0RA_0RE1LF_0RA1RE_---0LC_0LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_14 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RF_0LA1LE_0LC1LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_15 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD---_1RE1LE_1LF0RG_1LG1LD_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_16 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0RF_1LE1LF_0RB1LG_1LD0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_17 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0RF_1LE1LF_1RD1LG_1LD0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_18 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1RD_0RE0LF_0RG1LA_---1LE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_19 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RF1RC_0RA1LC_0LA0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_20 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_1LG1RE_1LB0RF_0LD1LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC2 mir=False *)
Lemma rrba_2554_21 : ~halts (TM_from_str "1RB1LC_1LB1LA_0LD---_1RE0LF_0RE0RA_0LC0LG_0LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_22 : ~halts (TM_from_str "1RB1LC_1RC1RE_0RD1LF_1LE1RG_1LF1RF_1RB0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_23 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LD1LB_1LE0RG_1RF1LF_1LA1LE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_24 : ~halts (TM_from_str "1RB1LD_1LC---_1RF1RA_0RG0LE_0LF1LE_1LD0RD_0LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_25 : ~halts (TM_from_str "1RB1LE_0LC1RF_---1LD_0LE0LA_1RF1LF_1LA0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_26 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_27 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD---_1LE1RE_1RF0LB_0RA1RD_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_28 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0RA_1LA1RF_1LD0LA_1RA1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2554_29 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RE_0RC1LA_0RF0RG_1LA1RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
