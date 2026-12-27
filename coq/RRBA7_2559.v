(* RRBA7_2559.v — 30 machine-checked BB(7) RRBA proofs (shard 2559) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2559_00 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_1RF0RB_1RG---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_01 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1LG1LF_1RG0LE_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_02 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE0LD_0RE1LC_1RA1RC_1LA1RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RA1LD_1RE0LC_0RF1RD_0LA1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LA0LD_1LA0RE_1RG0RF_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LA_1LA1RE_0LF1RB_1LG0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF1RB_1RF1LG_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_1RA1RE_0LF1RB_0LA1LF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_08 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD1LB_1RC0LF_0LC1RB_1RA1LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_09 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RF_0LA1LE_1RA0LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_10 : ~halts (TM_from_str "1RB1LB_1RC0RC_1RD0LE_1LA0RB_0LD0LF_0LG1RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RD0LE_1LE0RB_1LF1LD_1RE0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_12 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LE_1LE---_1LF1LG_1RB1LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_13 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RG_0RA0LE_1LG1LF_1RA0LE_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_14 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD---_0LB1LB_1LG1RF_0LG0RE_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_15 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_0RA1LC_1RF1RC_0LA0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_16 : ~halts (TM_from_str "1RB1LC_1LC1LE_1RF0LD_1LA1LG_---0LB_1RB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_17 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD0LB_0RE1LD_1RE0RA_---0LG_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_18 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RD_1LE0LE_0RF1LA_1RG0LD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_19 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD0RF_1LE---_0RG0LA_0LG0LD_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_20 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0RG_1RE0LA_1LF1RD_---1RB_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_21 : ~halts (TM_from_str "1RB1LD_1LC---_1RF1RA_0RG0LE_0LF1LE_1LD0RD_0LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_22 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_0RF1LC_0LB0LA_---0RG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_23 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE1LD_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_24 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0RD_1RD0RE_1RA1LC_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_25 : ~halts (TM_from_str "1RB1LF_1RC0LC_1RD0LD_1LE1RA_0RG0LA_---0RC_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_26 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RD_1RE1RA_1LD1RG_0RB0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_27 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD1LB_1RE0LE_1LA0RF_0LC0RC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_28 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1RB1LB_1LD1RF_0LA1RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2559_29 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RE_1LE1LB_0LA1RF_0LA1RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
