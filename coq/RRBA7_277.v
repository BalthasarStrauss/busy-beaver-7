(* RRBA7_277.v — 29 machine-checked BB(7) RRBA proofs (shard 277) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_277_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_1RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LD_0LG0LD_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1LE0LC_0RB1RF_0RG0RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RC_0LE---_0LF1LC_0RG0RA_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_04 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LE_1RE1RA_0RF0RD_1LC0RG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_05 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD1LG_1LE1LG_0LF---_0RG1LB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_06 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LG_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_07 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LA0LG_0RF0RE_1RC0LA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RC_1LG0LE_1RA0RA_1LA0RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LF_0RE---_1RF0LA_1LG0LE_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LG_1RF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_11 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RG_---1RE_0RB0RF_1LG0RD_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_13 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LE1LD_1RE1LF_0RG0RD_1LA0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RA_1LA1RC_0LF1LE_0LG0LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_15 : ~halts (TM_from_str "1RB0LB_0RC1LG_0RD---_0LE1RF_0RF1LA_1LE1RD_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_16 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1LC_1LF0LD_1RB0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_17 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RF0RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_18 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_19 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RA_1LA1RC_0LF1LE_1LG0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_20 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0LA1LF_0LG1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_21 : ~halts (TM_from_str "1RB0RC_1LA0RC_---1RD_1LE0RD_1LG1LF_1RD0LC_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LB1LG_0RA0RE_0LF1RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_23 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LF0RA_1LE0LC_---0LF_1RG0LD_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD0RB_1LE1LA_0RF0LE_1RG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_25 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RA_1RE---_1LA0LG_1RA0LG_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_26 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1RE1RG_1LA1RA_0LB1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_27 : ~halts (TM_from_str "1RB1RB_0RC---_1RD1RF_0LE1LE_0RA1LF_1RG0LD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_277_28 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE0LD_0LC0LG_1RA1RE_0RA---_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
