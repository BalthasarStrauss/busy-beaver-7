(* RRBA7_130.v — 30 machine-checked BB(7) RRBA proofs (shard 130) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_130_00 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_1LE1LF_0LC---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RG_0RA0LB_1LF0RB_1LA---_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_02 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LF1RD_0LE1RB_1LG1LA_1LE---_0RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RA0LG_1RA0RF_0RE---_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0LB0RE_1LA1RA_0RC1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RE_1LE---_1RA1RG_1LE1LB_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_1LD1RE_0RF0LB_1LA1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_07 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG0LD_1LA0LE_---1LF_0RG1LC_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0LA---_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_09 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1LB_0LE0RE_1RA0LF_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LE_1LF0LE_1LA1LD_0LE0LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_11 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD0LG_1LE0RA_0LF1LF_1RD1LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_13 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RD0RB_1LE1RF_1LB1RC_0RA0RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_14 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0LG0RB_1LF---_0RC1LD_0LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_15 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1RA_0RE0LE_1RA0LF_0LG0LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_16 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RD_1RB0LE_1LD0LF_1LB0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_17 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RC1LG_0LB0LE_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA---_1RA0LG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_19 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LC0RD_1RE---_1LF0LG_0RG0LE_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_20 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD---_1RE1LE_1LF0RA_0LD1LD_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_21 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LF_---0LA_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_22 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RA1LD_1LE0RF_1LF0LB_1LB1RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_23 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0RD_1LF1RE_1RC0LB_1RA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE1LE_1LB0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_25 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RA_0LF0LE_0RG0LD_0RE0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_26 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LC0LD_1LE1LG_1LF1RA_0RG---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_27 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LD1RC_0LG0LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_28 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_130_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0RB1RE_0LF1RB_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
