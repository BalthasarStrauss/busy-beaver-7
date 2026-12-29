(* RRBA7_3455.v — 30 machine-checked BB(7) RRBA proofs (shard 3455) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3455_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1RE1RD_0RB0LD_1RE1LG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LB_1LE1LB_0LA0LE_1RA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RA1LD_0LE0LB_0LF0LC_1RC1LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_03 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE1LD_1RF0LA_1LF0RG_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_04 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1RG_1LE1RF_1LF0LE_0RD0RG_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_05 : ~halts (TM_from_str "1RB1LC_0LA1LD_0LD---_1LE1LG_0RF1RF_0LA1RG_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_06 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RG_1LE1LD_1RG0LF_1LG0LG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_07 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LA_1LE1RA_0LC0LF_0RC0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RB1RD_0LB0RE_1RF---_1LG0RD_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_09 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD1RF_1LE0LD_0RC0LC_0RG0RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_1LF0RE_0LD1LC_0LG0LF_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RE0LD_0RF1RF_0LB0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE1LG_1LA0LF_0RG---_0LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0RE1LA_1RF0LA_0RB0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0RE0LE_1RA0LF_0RB0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_15 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RC_1RE1LE_0LA0RA_1RC1LG_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_16 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RB1LD_1LE1LC_1LF0RA_1RG1RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_18 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0LB1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_19 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE0LD_0RF0RG_0RC1RF_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_20 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1LA0RE_1LB0RF_0LD---_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_21 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LC0LD_1LE1LF_1RB1LA_1LD0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_22 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RG0LD_1RE1LB_1RA---_1LE1LC_1RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_23 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0LD_1LA1LE_1LF0LD_0LD0LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_24 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC1LD_1RA0LE_1LD1LA_1RG0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_25 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RE---_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_26 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RF_0LE1RG_1LB1LA_1LE0LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_27 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LF_1LC0RG_0LD0LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_28 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC0RA_1LF1LC_1RD0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3455_29 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RG_1LE1LA_0RG0LF_1LD1LG_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
