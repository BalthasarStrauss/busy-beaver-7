(* RRBA7_2207.v — 30 machine-checked BB(7) RRBA proofs (shard 2207) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2207_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RD_1LE0RE_0RF1LF_0LA1RG_0RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_01 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB0LG_0RB1LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_1LB1LF_0RC0LC_---0LG_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RB1RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_05 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0RC1RC_0LG0LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_06 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG0LD_1LA1LF_1RD0RE_---1RG_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LF0LC_0RE0RB_0LB0LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RB_0RD0LA_0RC0LF_0RF0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_09 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LF0RD_1LE1RD_1LB1LA_0RE---_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LG_1LG---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RF_0RE0RD_1LG1RB_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0RE_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_0LG1LC_1RA0RB_1RD1LB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_14 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_1RB0LC_1LF1LG_1RG0RA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_15 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_0LG1LB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_0LG1LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_17 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_1RD1LE_0LF0LC_1RC0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_18 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_20 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RG_1LE0LD_0RA0LF_1RC0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_21 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1RB_0RE---_1RF0LE_1LG0LF_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_22 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0LB_0LA1LF_1RB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LF1RB_0LA1LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_1RB1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_25 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0RA1LE_0LF1RG_0LG0RB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_26 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0LD_0RG0LE_1LF1LF_0RA0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_27 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE1RA_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_28 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LA1LC_---1RE_1RB1RF_0RE0LG_0RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2207_29 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1RE0LF_0RA0LB_0RG1LF_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
