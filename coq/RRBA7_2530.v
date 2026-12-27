(* RRBA7_2530.v — 30 machine-checked BB(7) RRBA proofs (shard 2530) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2530_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD1LB_---1RA_0LB1LF_1RG0RA_0RF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_01 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1LC_0RE1LF_1RA0RG_0LC---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE1LD_1LE1LC_1LF0RA_1RG1RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LF0LD_1LE0LC_1RA0RG_1RD1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE0RA_0LC0LG_0LF1LF_1RC1LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_05 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RF1LC_0LB0LA_---1RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_06 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_0RE1LC_1RA1RC_1LB0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_08 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RC0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LG1RA_1LE---_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_10 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RA_0LB1LE_1RC1LC_0LC0LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LC_1LA1LE_1LG0RA_---0RB_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0LE0RA_1LE1LF_1RG1LG_0LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD---_1RE1LE_1LF0RA_0LD1LD_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_15 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB1LC_1LE0LB_0LF0LA_1LG---_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_16 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RG0LD_1RE1LF_1RA0RE_1LF0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_17 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RG0LD_1RE1LC_0RF0RA_0LA0RD_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF0RE_0LB0LF_1RA1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_19 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_1RB0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RG---_0RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0RA1RE_0LF1RB_0RF1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LB1RE_0RB1RB_0LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LD1RE_0RB1RB_1RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_25 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_0RB1RE_0LF0RC_0LA1LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_26 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1LB1RE_0LF0RC_0RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_27 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RC1RE_0LF1RB_0LA1LF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_28 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RG_0LA1LE_0LC1LF_0RA---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2530_29 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---0RE_0RF0LA_1LG0RG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
