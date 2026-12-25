(* RRBA7_135.v — 30 machine-checked BB(7) RRBA proofs (shard 135) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_135_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA0LD_1LE0LF_1RF0LC_0RG0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RC1LG_1RC0LE_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_02 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0LC_1LE1LB_0RA---_0RG1RF_1LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1LE0LG_1LF---_1LA0RF_0RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1LE1LE_1LF0LC_1LA0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_0LE1LG_0RB---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LB0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_0LE0RD_1LF---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RA1LD_1LE0LG_1RF0RE_---1RC_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_09 : ~halts (TM_from_str "1RB1LB_0LC---_0RD1RC_1LE1RF_0LF0LA_1LG0LE_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RG---_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_1LE---_0RE0RF_0LB1RF_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0RE0LA_0RB---_1RA0RE_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RB1LD_1RA0LC_1LC0RF_1RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1LA_0RG0LE_1LC1LE_---0RA_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LB1LD_1RD0RA_0LF0RG_1LD1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_16 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RA0LD_1LB1LG_0RF---_1LC1RC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_17 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RA_0LF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_18 : ~halts (TM_from_str "1RB1RG_1LC---_0RA1LD_0LE1LF_0RE1RC_1RA0LD_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RF_1RB0LE_---0LF_1LG1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_20 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RA_0RF0LE_---0LF_1RA1LB_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_21 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_1RF0LE_---1LF_1RB0RA_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_22 : ~halts (TM_from_str "1RB0RB_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_23 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA0LF_1LG1RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_24 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RB1LE_0RA1LF_0LG0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_25 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RB_1LE0LG_1LF1LA_0LA0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_26 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD0LC_1RA---_1RF1LF_1RG0LE_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_27 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0LB_1RE---_1LA1RG_0RE0LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_28 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD0RG_1RF0LE_1LF0RF_0LC0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_135_29 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1LG_1RE0RA_1LC1LF_1LE1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
