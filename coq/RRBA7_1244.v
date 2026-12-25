(* RRBA7_1244.v — 30 machine-checked BB(7) RRBA proofs (shard 1244) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1244_00 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_0LE1LF_---1LF_0LA0LG_1RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD1RF_1LE1LB_---1RC_1RC0LD_0LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LA1LD_1RE1LC_---0LF_0RB1LF_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_03 : ~halts (TM_from_str "1RB0RD_1LC1LG_---0LD_1LE1RD_1RF1LB_1RD1RA_0RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA---_1LD1LE_0LF0LG_0RA1LF_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_05 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RA1LD_1RE0LF_1RB1RD_0RC1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE1LC_1RA0LG_1LB1RE_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE0LC_1LA1LG_1LD0RA_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0LE_1LC0RF_1LA1LC_1RB1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_1RA0LF_1RD0LE_0LB1LA_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_0LE1RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_11 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0LF_0RE1RE_1LC1RC_0LA0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_12 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE0RD_1LE1LA_1LA1LG_1RA1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0RC_1LF1RD_0LG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_14 : ~halts (TM_from_str "1RB1LD_0RC1LB_1RD0RE_1LA0LC_0LD1RF_0RA1RG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_15 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD1RF_0LA1LE_---0LA_0RG1LF_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_16 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RF_1LA0RG_0RD0LC_0LF1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_17 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0LG1LA_1LF0LD_1LA0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_18 : ~halts (TM_from_str "1RB1LG_0LC0LA_---0LD_1RE0RE_0RF1LB_1LE1RF_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_19 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RB_1LE0LC_0LG0LF_1LD0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_20 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RA_1LE0RA_1RC0LF_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_21 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1RA1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_22 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RG1LA_---1LE_1LF0LE_0LC0RG_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_23 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_0RE1LC_1RF1RC_1LE0RG_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LG0LD_1RA---_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_25 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LC0RB_1LE1LD_1LF0RG_0RG1RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_26 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LD_0RE1RA_1LA---_1RC0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_27 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RC0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_28 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_1LE0LD_0RF1LG_0RA0LE_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1244_29 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_---0RA_1LF0RF_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
