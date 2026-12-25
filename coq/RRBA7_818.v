(* RRBA7_818.v — 30 machine-checked BB(7) RRBA proofs (shard 818) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_818_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA0LG_0RB1LA_1LE0LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_01 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD0RB_---1LE_1LF0LE_0RC0LA_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_0RB1LC_0LC0LF_0RA1RG_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LB1LD_0RE0LA_0RB0LF_1RD---_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_04 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RC_0LA0LE_0RA0RF_1LG0RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1LE1RE_0RC0LF_0LA0LF_0LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_06 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LC0LD_1LA1LE_---0LF_0RA1LG_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_07 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD1RA_1LA1LF_1LB0RC_0RF0RG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_08 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_09 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_1RE0RD_1LF1RE_0LA1LG_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LF1LE_1LD0LB_1LG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_11 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RG_0RE0LF_1LE1RA_1RC0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_12 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD1RC_1LB1LE_0LF0LD_0RA0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF0LD_0RE1LF_1RD---_1LA0LC_0LF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LD0LB_1LE0RF_1LA0RD_1LB1RD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_15 : ~halts (TM_from_str "1RB1RB_0LC---_0RC1RD_1LE1RF_0LA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_16 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LC_1RE0LG_0RB0RF_1RC1RA_0LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_17 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_1RA1LE_1RB0LF_0RC0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_18 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RA_1LE0LA_0LF0LE_0RF1RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_0LC1LE_0LF0RC_1RC0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LC_0RA0LE_0LC1LD_0RG---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_21 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LB_1RE1LE_0RF0LG_---1RA_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_22 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_---0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_23 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE0LG_1LA0RC_1RA1LD_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_24 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RF_0LE1LB_1LA---_0LE1RG_0LD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_25 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_0LE1LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_26 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_27 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD1LG_1RE---_0RF1LE_0LG1RA_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_28 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RD1LD_1LE0RG_1RB1LC_---1LB_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_818_29 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LF0RD_1RE0RD_0RC0LA_1LA1LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
