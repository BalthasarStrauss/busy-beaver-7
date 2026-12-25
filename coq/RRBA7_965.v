(* RRBA7_965.v — 30 machine-checked BB(7) RRBA proofs (shard 965) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_965_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE0LD_0LE0LF_1RA1RG_0LC0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LD_1LE1LF_1LC---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1LE0LD_1LF0LC_1LA---_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_03 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD0LE_0LE1LG_1RA0LC_1LA0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LG1LA_0RA1LE_0LF1LC_0RG---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RD---_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RD_0RG1LF_1RC1LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_07 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD1RC_0RB1LE_0LA0LD_0RB1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_08 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LD1LA_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_09 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LB0LF_0RE0RB_1LF1RE_1LG1LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RE1RB_1LG---_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_11 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RC_1LF0RA_1LA---_1LG0LB_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_12 : ~halts (TM_from_str "1RB1RA_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_13 : ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_0RE1LD_1LF1RE_1RG1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_14 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_0LG0RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_15 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1LE0LC_0RB1RF_1RG0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_16 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_0RB0LD_1LF0RG_1LG0LA_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_17 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1LD_1LE0RF_1LF1RE_0RG1LC_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_18 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RA0RA_1LF0RB_0LG0LA_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_19 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_1RB1LA_0LF---_1RG0RG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_21 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RC_1LF1LE_0RB0LD_1RB1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RF0LD_0LE1LE_0LB0LG_1LA1LF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_23 : ~halts (TM_from_str "1RB0RE_1LC---_0RG0LD_0RD1LE_1LF0LC_1LC1LA_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_24 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LG0LD_1LA1LE_1RB0LF_0RG0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_25 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LA0LD_1LE---_0LC1LD_1RB1RG_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_26 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LD_1RA1LE_0RG0LC_0RE---_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_27 : ~halts (TM_from_str "1RB0RG_0LC1RG_0RA1LD_0RE1LF_---1RA_0LG0LA_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_28 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RF_0RA0LE_0LC0LF_1RC1RD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_965_29 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
