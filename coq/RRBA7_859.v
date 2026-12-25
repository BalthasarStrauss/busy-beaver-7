(* RRBA7_859.v — 30 machine-checked BB(7) RRBA proofs (shard 859) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_859_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_0RE0RB_1RE0RB_1RA0LF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LD_1LA1RE_1LB0RE_1LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD1LF_1LE1RA_0LA1LG_1RE0LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_1RD1LE_1LA0RF_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD0RC_0RE1RA_1LE1RF_---1LG_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_---1RE_0RF0RE_1RB1RF_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_06 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LG0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LF0RD_1LA0LE_0RB1LG_1LG---_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_08 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LE1LD_0RA1LC_0RB1LF_0LD1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LC_1RE1RD_---0LF_1LB1LG_1RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_10 : ~halts (TM_from_str "1RB1LB_0LC---_1RC0RD_0RE0LA_1LF1RE_1LD1LG_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_11 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RE_0LF1LA_0RC0LA_---0LG_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1RC_1LE0LA_1LB0LG_---1LD_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RD_1LE1RD_0RB1LF_1LG0LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_14 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RC_1RC1LE_0LA1LB_1RF0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_15 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE0RE_0RB0LF_1LG---_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_0RC0LC_1RG1LA_0LE---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_17 : ~halts (TM_from_str "1RB0RB_0RC1LB_1RD0LB_1RE1RC_1LF1LE_1RA0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_18 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0LC_0RD0RE_1RB1RA_---1RG_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_19 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_1RE0LG_1LC0RE_0LC1LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_20 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_0LA1LF_0RB0LG_1LD0LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_21 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_22 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LF_0RF0RE_0RG1LD_0LA1RD_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LG1LE_1LF0LA_0RE0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LF0LD_1RA0LG_0RC1RA_1RG---_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_25 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RA_1LF1LE_1LC0LE_0RF0RC_1RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_26 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LE_1LC1RD_1LF0LG_1LA0RD_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_27 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0RA_1RE1LA_1RC0RF_1RE0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_28 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RG_1LA1RA_0LA0LF_---1LG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_859_29 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RB1LD_1LC1LA_0RC1RE_1LG1LD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
