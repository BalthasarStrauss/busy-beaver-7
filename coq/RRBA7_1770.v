(* RRBA7_1770.v — 30 machine-checked BB(7) RRBA proofs (shard 1770) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1770_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_01 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE1RD_0RA0RE_1LF1RD_0LG1LE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF1LD_0LE1LB_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_03 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LG1LD_1RB1RA_---1RF_1LC0RF_1LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_---1LD_1RE1LE_0RF0LB_1RB1RA_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_05 : ~halts (TM_from_str "1RB---_0RC---_1LD1RA_0LE0LG_1LG0RF_1RE1RD_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_06 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RG_1LE0LF_1LA1RA_0RB0RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_07 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LF1LB_1RA1RG_1RA0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF0LF_1RG0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_0RG1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_0RG0LE_1RA0LF_0RG1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RG_1LA---_1LF0RE_1LB1LD_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_12 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LG1LD_1LE0LC_0LF---_1LC0RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_1LE0RB_0LB0LF_0RC1LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1LA1RA_1LF0LF_0RG1LE_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_15 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_0LE0RG_0LG0LF_1RB0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_16 : ~halts (TM_from_str "1RB1LB_1RC0RB_0LC1RD_1LE0RB_1LF0LE_1LA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD---_1LE0RG_1LF0LF_1RB1LD_1LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LG1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_19 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LF1LD_0RB0LA_0LG1LC_0RC---_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_20 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_0LE1RC_1LC0LG_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1LE1LF_1RE0LD_1LA0RF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_22 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_23 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LF1LD_1LE1LC_1LA0RG_0RG---_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_24 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_0LE1RF_1RG1RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_25 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1LE---_1RB0LC_0RA1LE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_26 : ~halts (TM_from_str "1RB---_1LC0RD_0RB1LA_1LE1RD_0RC1LF_1LD1LG_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_27 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_28 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_0LA0LA_0RF1LD_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1770_29 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RE_1LA1RG_0LA0LF_1LA0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
