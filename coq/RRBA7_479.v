(* RRBA7_479.v — 30 machine-checked BB(7) RRBA proofs (shard 479) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_479_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LF0RB_1RD---_0LC0LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LB_1RE1LG_1LF0LF_0RB1LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA1RD_1LC0RE_1RF0LB_1LE0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_03 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RD_1LE1RD_0LA1LF_1LG0LE_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE0LA_1RA0LG_1RE1LF_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_0LE0LG_0LA1LF_1LB0LD_1RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_06 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_1LG0LF_1LA0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LE1LD_0LB1RG_1RF0RD_0RD---_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_08 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RA0LD_1RE0LF_1LA1RA_---1LG_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD1LA_0LC1LE_1LF1LG_1RF0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RA_1RF0LE_0RF0LF_0RA1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_11 : ~halts (TM_from_str "1RB0RB_0LC0RE_---1LD_1LA1LF_1RF1RE_1RA0LG_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LE0LG_1LA0LF_---0RG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_13 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1LD_1LE1LB_1RF0LB_0RA0RB_0RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RC_0RB1LE_0LF0LD_0LG0LA_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_15 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RB_1RC1LE_1LA1LF_1RG0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_16 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE1RD_0RD1LC_0LA1LG_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_17 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LA0LD_1LA---_1LA0RF_1RG0RF_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF1RB_1RF1LG_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_19 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RD_1LE1RD_0RB1LF_1LA0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_20 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA0LC_0LF0RE_0RG0LD_1RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_21 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RG1LD_1LE0LC_1RF0RE_---0RA_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_22 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---0LG_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LA0LD_0RE1LE_0RB1LG_1RB0RC_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_24 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RC_0LE1LA_1RB0RB_1LG1LD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_25 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_0LE---_0LF1LC_0RG0RA_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_26 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_0LE0LF_1RA1RE_1RA1LB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_27 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RC_0RE1LA_1LF0RD_1LC0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_28 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LD_1LA0RB_1RB0LD_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_479_29 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RC1RD_1LE1RF_1LE1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
