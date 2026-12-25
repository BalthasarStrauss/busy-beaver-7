(* RRBA7_1768.v — 30 machine-checked BB(7) RRBA proofs (shard 1768) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1768_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LF0LD_0RA1LE_0LG0LF_0RG0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_01 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_0LB1LB_0RA0RF_0LC0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_02 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0LD_1LE0RF_1RD0LB_0RE1RG_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE0LD_0RF0RG_0RC1RF_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_04 : ~halts (TM_from_str "1RB---_0RC0RD_0RD0RA_1LE1LB_0LF1RG_0LG0LD_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_05 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1RC1LE_1RG0LF_1LC0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_06 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_0LE0RC_0RA0LG_1RA1RE_0LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF0LD_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0RD_1LB0LC_1RC1RF_1RE0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_0LG1RC_1RF---_0LG0RA_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_10 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_0LB---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_11 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RA1LF_1RB0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_12 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0LD_1LE1LG_0LB1RC_1RA0RF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_1LB1LF_0RC1LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_15 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LE1LB_1LF0LB_0RE1LG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_16 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LB1RA_1RC1RF_1RE---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_17 : ~halts (TM_from_str "1RB0LG_1LC0LB_0LD1LA_1RE0RF_0RF---_1RG0RD_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_18 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LD0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_19 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RG---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_20 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_1RB0LF_0LA0RE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_21 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD0RA_1LE0LD_1LA1LF_0RG0LF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_22 : ~halts (TM_from_str "1RB0RE_0LC1LD_1RA1LB_0RA1LB_---1RF_0RG1RA_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_23 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_24 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RF0LD_1RE1LF_1RB---_0RG0LG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_25 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD---_1LF1LB_1LE1LF_0LG0LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_26 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RC_0RE1LG_0LB1LF_0LA0LC_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_27 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RC_1LE1LB_0LA1LD_0LG1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_28 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LF0RC_0LA1LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1768_29 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LA0RE_0LA1LC_1RG1RF_0LB0RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
