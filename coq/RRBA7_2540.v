(* RRBA7_2540.v — 30 machine-checked BB(7) RRBA proofs (shard 2540) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2540_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RA_0LE---_0RE0LF_1LB0LE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0RF_1LB0RA_1LD0LC_1RC1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_0LB0LE_0RA1LA_1LG1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_---1LC_1RA0RB_0LB1LG_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD1LB_1RA1LE_0RA0LF_0LG---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_05 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1LA1LD_0LA1RF_1LC1RE_0LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_0LE1LE_0RF0RG_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LF_1LA---_0LC1LF_1LA0RG_0RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RE_1LA1LC_0RB0LF_0LG---_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LD1LB_1RE0RC_0RB0LF_1LG1LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_10 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LE_1RE1RB_1LA---_0RB0LD_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RE1LD_0RA1LE_0LG0LB_1RG0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_0RE0RA_0LF1RF_0LB0LA_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1LC_---0RA_1LB1RA_1LG0LA_1RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RG_1LB0RA_1LD0LC_0LB---_1RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_1RG1RA_1LG0RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_16 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LD1LC_1LE0LB_1LF---_1RA0LG_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0LD_1LE0RA_1LC0LA_1LG---_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_18 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RF_0LE0LF_1RC1LC_1LE0RG_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_19 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE1LA_0LC0LF_0RF0RA_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_20 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RG1RD_0RG0LE_---1LF_0LD0LA_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_21 : ~halts (TM_from_str "1RB0LC_0LC1LG_---1LD_1RD0LE_0LD0RF_1RA1RF_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_1LF0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RF_1RG1RD_1RA1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RE0RF_1RG1LB_0RF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_25 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE---_0LE0LF_1RG1RA_0LG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_26 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC1RD_0RB1LE_0LA0LF_1LA---_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_27 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RD1LA_0LA1LE_0LA0RF_---1RG_0RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_28 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RG1LD_1LE0LG_1LA1LF_1RC---_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2540_29 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE0RG_1RD1LA_1LD0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
