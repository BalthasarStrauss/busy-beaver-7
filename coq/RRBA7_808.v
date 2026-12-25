(* RRBA7_808.v — 30 machine-checked BB(7) RRBA proofs (shard 808) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_808_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RF_1LE1RG_0LD0RF_1LF1LA_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_1LE1LF_0RD0LD_0RG0LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LC_1LA1LF_0LG0RC_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_03 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LE1LB_1LF0RD_0RE1LG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD1RC_1LA1LE_1LG0LD_---0RC_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1LE1LF_0RA---_0LG1LA_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RC1RB_1LE1RD_1LF1LA_---1LB_0RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD1LB_0RE1LG_0RA0RB_1LE0LB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_08 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0RD_1RC0RD_1LF0LE_1RD0LG_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_09 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_1RE0LE_0RE1LA_---0LG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE0LD_0RF0LE_0RC1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_11 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD0RB_1LE1RC_1LG0LF_0RE1LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_12 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE1LD_0RB0LF_1LF1RA_0LA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD0RD_0RE1RD_1LE0LF_0LA1LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RB_1LB1LE_0LF0LG_0RB---_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LB_0LE---_1LA0LC_0RG1LA_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_16 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LG1LD_1RE1LD_---0RB_1LG0RF_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_17 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RF0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_18 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_0LG1LB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_19 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RA_0LF1LE_---0LF_1LC1LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_20 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1RF_1LE0LE_0LG0LF_1RA1RC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RF1LA_1RA1RE_0LF0RC_---1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_22 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA1LD_0RB1LC_---1RF_0RG1RB_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_23 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0RE_1LA1RF_0LG0RD_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1RF1RG_0LE1RC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_25 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LG0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_26 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_27 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE0LG_1RF1LF_1LG1RC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_28 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RA_1LD1RE_0RG1LF_0RD0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_808_29 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0RD_0RB1LB_1RG0LA_0LC---_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
