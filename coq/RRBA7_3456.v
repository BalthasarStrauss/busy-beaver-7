(* RRBA7_3456.v — 30 machine-checked BB(7) RRBA proofs (shard 3456) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3456_00 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1LE0LF_1RB0LF_0RB1LG_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_1LA---_1LF1RB_1RG0LG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_02 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_0LA0RE_0RF1LD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD1RD_1LB0LE_1LG1LF_0LC1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_04 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RG_0LE1RF_0LE1LA_---0RB_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RA_1LE1LA_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_06 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LB_1RA0RF_1LC0RD_---0RG_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RC0LF_0RG0LG_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_08 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RF_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RA1LD_0LE0RA_0RF0RG_0RB---_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_0RD0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_11 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LG1LD_1RE1LE_1LC0RF_0LG1RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_12 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RA_1LE0RE_0LA1LF_1LB---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_13 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD---_0RE1LF_0LF0RB_1LG1LD_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LD1RE_1LF1RA_0RG1LB_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_15 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LC1LD_0LE1RA_1RE0LF_1LG1LD_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_16 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD---_1LE0LG_1RA0LF_1RE0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_0LA1RG_0RA0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE0LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_19 : ~halts (TM_from_str "1RB1RG_1LC1LF_---0LD_1LE1LG_0LF1LF_1RA0LB_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_20 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LB0RA_1LF1LC_1RA0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_21 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1LB_1LE0RG_1LF1RF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_22 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0RC_0RG0LA_---1LE_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_23 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LA_1LE0RB_1LA1LD_---0LE_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_24 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LG0RD_0LB0RE_0LF1RC_1LD---_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_25 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA1LE_1LF0RG_1LD1RD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_26 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RF1LD_1RE0LC_0RG1RD_1RA---_0LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_27 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LD_0RF0LE_1RA0LC_1RE1RD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_28 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_0RC0LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3456_29 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RD_1RE1RB_1LD0LA_---0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
