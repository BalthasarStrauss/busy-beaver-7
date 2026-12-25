(* RRBA7_719.v — 30 machine-checked BB(7) RRBA proofs (shard 719) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_719_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0LE1LF_0RC---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RE1LD_1LB1LG_1RE0LF_---0RA_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_02 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1RC1RE_0LF1RB_0RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_03 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RB---_0RD1LA_1RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RF0LE_0LF1LA_1RG0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RB1LE_1RF0LA_0RE0LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_0LD0LF_0RA1LA_0RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_07 : ~halts (TM_from_str "1RB1LE_0LC1LG_0RC1RD_1LA1RE_1LF0RD_1RE0LB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RA_1LE---_0LF0LE_1LB1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_09 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RD_0LA0RD_1LF1LC_0LG0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_10 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RF1LD_1LA0LA_1RD0RD_1RG1LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_11 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RC_1RE0RF_1LF1RD_1LD0LA_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA---_0RG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_13 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LE0LD_0LB0RF_0RD---_0LB0RG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_14 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RD1LC_---1LE_1LF1RB_1LA0LG_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_15 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RF_1RG1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_16 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RA0LD_0LB0LF_1RA0RF_0LG0RE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_17 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE1RE_0LE0LF_1LG1RC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_18 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1RE1LE_0RA0LB_1LG0LG_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LB0LD_0LE0RF_0LF0LB_1RA---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_20 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_1LE1RA_1LF1LC_0LG0RB_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RF_0RB1LE_1RB0LD_0LB0RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_22 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF1RF_0RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_23 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LE_1RC0LG_1LC0RF_0LB1RE_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_24 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_0LE1LD_1LF0RF_0RG1LG_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_25 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_1LF0LE_1RA1LD_1LB1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_26 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_---0RB_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_27 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RF1RE_0LE1LA_1RF0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_28 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LB_0RE---_1LA1RA_0LB1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_719_29 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RE_1LF---_0RC1LA_1LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
