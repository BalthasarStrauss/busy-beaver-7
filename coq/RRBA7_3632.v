(* RRBA7_3632.v — 30 machine-checked BB(7) RRBA proofs (shard 3632) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3632_00 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0LF_0LE0RG_1LF1LE_0RC0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_01 : ~halts (TM_from_str "1RB1RA_0RC1LG_0RD0LA_1LE1RD_0LF1LB_1LA---_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LD_0LB1LA_1RF---_1RG0LG_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_03 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RF1LE_1RA0LD_1RG---_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF0RG_1LA0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_0LA1LE_1RF1LA_1LC1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_06 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RG_0LE---_0LF1LE_1LB0LC_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_07 : ~halts (TM_from_str "1RB0LC_0RC1RC_0LD1LD_1RE1RG_1LF1LA_---1LE_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_08 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0RD_1RE1RC_0LE0LB_1LA0LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_09 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RE_---0RE_1LB1RF_1LA0RA_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_10 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0LG_0RE0LA_1LF1LG_1LA0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LE_1LB1LG_1RA0RF_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA1LD_1RA0LE_0RA1LF_1RF0LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_13 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RF0LD_1LE1LD_1LB0RG_---1RA_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_14 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LE0LD_1LB0RG_0RA---_1RA0RD_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_15 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LA0RF_0LG1RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_16 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RC1LD_1LE1RG_1LA1LF_0LG---_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_17 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_0LG1LC_1RA0RB_0LB1RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_18 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD---_0RE1LA_0RF1RE_1LA1RA_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_19 : ~halts (TM_from_str "1RB0RB_0RC0RA_0LD0LF_1LE0LG_1RB1LB_1LD0RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_20 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0RE_1LC---_0RA1RF_1LB0RG_0LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_21 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_0LE1LA_0LF0RG_1RC1LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1LA1LC_1RC0RA_1RF1RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_23 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_0LE1RD_0RC0LA_1LA1LG_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_24 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0RF_1LB0RA_1LC1LG_---1RD_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_25 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_0RD1LE_1LF0LD_1RF0RA_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_26 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LE0RA_0LF1LG_1RC1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_27 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF1RA_0RD1LA_1LE0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_28 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1RD_1RB0LE_1LA0LF_0RD0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3632_29 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LE_1RB1RC_0RF0RB_1RF0RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
