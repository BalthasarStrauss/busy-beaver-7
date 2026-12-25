(* RRBA7_715.v — 30 machine-checked BB(7) RRBA proofs (shard 715) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_715_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_0LE0LE_0RA1LA_1LG1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD1LD_1LE---_1RB0LG_0RB1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0RC_1LE0RA_1RA1LG_1RD---_0LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LA1LD_1LE1LA_0RF---_0LC1RA_0RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LD_1LE1RF_0LB0LE_0RD0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LA1RD_1LE0RD_1LF1LC_0LE0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_07 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RA_0LF0LE_0RB0LD_0RE0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_08 : ~halts (TM_from_str "1RB1LC_0RC1RA_0RD0LE_1LD0RB_1LA1LF_0LG0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_09 : ~halts (TM_from_str "1RB1LE_1LC0LB_0RE1LD_1LC1LG_0LB0RF_1RF0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1RB0LE_0LC1RB_0RC0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1LA_0LE0RE_0LF0LC_0RF0RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_12 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LF_1RE0RA_0LG0LB_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RB1LD_1LA1LE_0RA0LF_0LG0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF0LD_1LA1LG_0RC0RB_0LA---_1LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_15 : ~halts (TM_from_str "1RB1RE_1LC---_1LF0LD_0RE1LG_0RF0RA_1LD1RF_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_16 : ~halts (TM_from_str "1RB1RF_0RC0RC_0RD0LA_1LD1RE_1RG1LC_0LG---_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_17 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1LE0LA_1LF0RA_1LG0RA_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_18 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LC_1LE0LF_0RF1RC_1RD0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_19 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1LG_1RE1RD_1RF0LB_0RG1LC_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_20 : ~halts (TM_from_str "1RB---_1LC0RB_0RF1LD_0LE0LG_1LA0RE_1LG1RF_1LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_21 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC0LE_1LF0RA_0RG0LA_1RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_22 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1RE_1LA0LG_0RC1LF_0LB0LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_23 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1LE0RE_1RB0RE_---0LG_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_0LE---_0LF0RG_1RG0RF_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_25 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RF_---0LE_1LG1LA_1RA1RB_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_26 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_1LF0RE_0RC0LF_0LA0LF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_27 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LF1LD_0RE1LA_---1RA_0LC1LG_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_28 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RF_0LG0RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_715_29 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RG1RC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
