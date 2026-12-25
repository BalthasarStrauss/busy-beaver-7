(* RRBA7_851.v — 30 machine-checked BB(7) RRBA proofs (shard 851) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_851_00 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_0LB0RA_1RF1LE_1LG1RC_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0LD_0RB0LD_1LD0RF_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD---_1LE0RE_0LB1RG_0LA1LD_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_0RD---_1RE1RA_1LF0RD_0RE0LG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RB_---1RE_0LF1LC_1LG1LF_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_05 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_1LE0LA_0LA1LC_0RD0RG_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_0LE0LA_1LB0LF_1LG0RG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF0LD_1LE0LC_0LB---_0RA1RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LB0LG_1LA0LD_0RB0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_09 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD---_1RG0LE_0RD1LF_1RA0LE_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_10 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LC1LD_1LA0RE_0LB1RD_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_11 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE0LD_1RD1RB_0LF---_1LF1RG_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_12 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RC_1RA1LE_0LG1LF_1RC0LG_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_13 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RF_0LA1LE_0LD1LC_0RG0RE_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF0LD_1LA0LB_0RC---_1LD0RG_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_15 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0RD1LE_0LF---_0RF0RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_16 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RA0LD_1RC1LE_1RB1LF_0RG0LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG1LA_0RF0LC_0LD0LB_1RA---_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1LF0LF_1RG0RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_19 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LD_1LE1RE_0LF0LE_1LA0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_21 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LG1LD_0LE0LF_0LF1RF_1RA0LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RE0RE_0LB0LF_1RA1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_23 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD---_0LF0RA_1LF0LD_0LA0LG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_24 : ~halts (TM_from_str "1RB1RB_1RC---_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_25 : ~halts (TM_from_str "1RB1RD_1LB1RC_1RA0LD_1RF1LE_0RF0LC_1LA1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_26 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD0LB_1LE0RA_0LA0LF_1LG---_1LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_27 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_0LE1LE_1RC1LC_1RB0RG_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_28 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LA0LB_0RF1RF_0RA0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_851_29 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA0LD_1RA1LE_0LG0LF_0RC0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
