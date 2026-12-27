(* RRBA7_2527.v — 30 machine-checked BB(7) RRBA proofs (shard 2527) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2527_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LG_0RE---_1RF0LC_1LA1LE_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_01 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LC1RD_1LE0RB_1LA0LF_0LE---_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_02 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RA_1LB1RD_1RF0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0LF_0RB1RF_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0RF_1RC1RE_0LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RD1RA_1LE1RC_1LB0LD_1RG1LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_06 : ~halts (TM_from_str "1RB0RB_1RC1LE_0LD0RG_1LD1LB_1LF---_1LB0LA_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_07 : ~halts (TM_from_str "1RB0RC_0LC0RB_1RG1LD_0LE1LA_1RF0LD_1RG---_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_0RD1RA_1LE0RG_1LF1RC_0LB0LF_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1LE0LA_1LB1RE_0RG1RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0LE_1LE1LB_1RA0LC_1RG0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_1LE0LA_0LF0LF_1RA0LD_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_12 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_0RD1LE_1RA0LF_1LC0LD_0LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_13 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_---0RE_1LF1RE_1LB1LG_0LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_14 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RE_1RE0LG_1RF0LG_0LG1LF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_15 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RA_1LE1RC_---1LF_1LG1LD_1RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_16 : ~halts (TM_from_str "1RB1LB_1LA1LC_0RA1LD_1RE0LE_0LC1RF_0RC1RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_17 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LA1LD_1LE0RE_1RF0RG_---0RB_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_18 : ~halts (TM_from_str "1RB1LC_1RC1LC_0LD0RF_1LE1RD_0LB1LB_---0RG_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE1LG_1LA0LF_0LE---_0LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_20 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RA_1RE1LE_1LB1RF_0RE1RE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_21 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1LD_0LE0RE_1RG0LA_1LF0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_22 : ~halts (TM_from_str "1RB1LG_0LC0LE_0LD1LC_1RD0RA_1LF1LE_1LG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_23 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD1RF_1LE1RF_---0LA_0LA1RB_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_24 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LD0RB_0LE1RF_0LA1LE_1RB0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_25 : ~halts (TM_from_str "1RB1RA_0RC0RF_0LD1RB_1LE0LA_0RA1LD_0RG1LF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_26 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD1LG_1LE1LG_1RF---_0RG1LB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_27 : ~halts (TM_from_str "1RB1RA_1RC1RE_0LD---_1LE0LD_0RF0RA_0RG1RF_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_28 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0LD_1RD1LE_0RF0LC_1LB0RE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2527_29 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LD0LC_0RE0RB_0RF1RE_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
