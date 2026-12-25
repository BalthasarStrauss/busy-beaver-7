(* RRBA7_1243.v — 30 machine-checked BB(7) RRBA proofs (shard 1243) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1243_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LG1LD_1RE0LA_0RB1RA_1RA0LE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_1RC1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE1LF_1LB---_1LG0LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_0LG0RD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_0LF0RB_0RA---_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_05 : ~halts (TM_from_str "1RB1LF_1LC0LD_---1LD_1RE1LE_0RA0LB_1RG0RG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB1RC_0RC1LE_1LA---_1LD0LG_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_07 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LA1LC_1RG1RE_0RB0LF_0RD1LF_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_08 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RE1LD_1LC1LF_---0RA_1RE0LG_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD0LC_1LE0RG_1LA0LF_0LE0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_10 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_1RA0RA_1LB1RC_0RA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF0LD_1LE0RA_1LC0LA_1LG---_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_12 : ~halts (TM_from_str "1RB---_1LB1RC_0LF1RD_1LE0RC_1LG1LD_1LF0LE_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_13 : ~halts (TM_from_str "1RB---_1LB1RC_1LF0RD_0LE1RC_1LE0LF_1LG1LC_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1LD_1LB1RE_1RF0LF_0RA1LG_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LF_1RD1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_16 : ~halts (TM_from_str "1RB---_1LC1LE_1LG0RD_1LB1RD_0LA1LF_1RG0LB_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_17 : ~halts (TM_from_str "1RB---_1LC1RC_1RD1RB_1RE0LG_1RF0LG_1LD0RA_0LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_18 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RD_1RG0LE_1RD1LF_1RF0LG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_19 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RB_1RE0LG_1RF0LG_1LD0RA_0LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_20 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LE0RD_1RC1LA_---0LF_1LD1LG_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_21 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1LB_1LE0RG_1LF1LC_1RD1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LB_0RA1LG_0LF1RB_1LA---_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_23 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0RD_1LE1LF_1RD0LG_1LD0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_24 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RE1LD_1RE0LF_1RG1RF_1RD0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_25 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_1LG0LE_1LB0LF_---1LD_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_26 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE1LD_0LC0LE_1LA1LG_0RF0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_27 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RE_1RG1LE_1LE0LF_0RD1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_28 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_0RC0LC_1RF1LA_1RA---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1243_29 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE1LF_1LD1RE_0LD0LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
