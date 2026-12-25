(* RRBA7_1953.v — 30 machine-checked BB(7) RRBA proofs (shard 1953) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1953_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LE0RD_0LC1LA_1RG0RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_01 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RC_1RE0RA_1LF1RC_1LG0LF_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LF_0LC0LE_0RC1RA_0RE0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_03 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0LE0LD_1RE0RC_1RG0RA_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE0LC_1RA1LF_0RG1RB_0LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_05 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1LA1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_06 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RB_1LD0LE_0LG1LF_1RB1LC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD0LC_1LE0LG_1LA0RB_1RB1RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_08 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD1LB_0LE0RD_1RA1LG_0LA1RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE1LD_1RD0LE_1LF1LB_1LG0LA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_10 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE0LG_1LB1RE_1LD0LB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_11 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LC1RD_0RF1LE_---0LA_1LB1RF_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_0RB0LF_1LF1RE_1LG1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LC0LD_1LA0LF_0RC1RE_1LG1RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0LA_1RD1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RG_1LA0LF_0RB0LD_0RC0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LC_0RE1LA_0RB1RD_1RA1RE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_18 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RG0LE_1LD0LF_1RA0LD_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LG1LB_0LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RG_0RD1RE_1LF1RB_1RG1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_21 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RC_1LB0RG_0RF1LF_1RC0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RG0RG_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_23 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1LE1RE_1LD1RF_1RG1LC_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_24 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0LB_1LF0RE_0RF0LA_0LG1RE_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_25 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_0RE0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_26 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RG1LD_1LE1RF_1LA0LD_0LC0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_27 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RF1LD_1RE0LA_0LC1LE_0RA---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_28 : ~halts (TM_from_str "1RB1LB_1LC0RC_1LA1RD_0LE0RB_---0LF_1LG1LB_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1953_29 : ~halts (TM_from_str "1RB1LC_0LB0RC_1LD1LA_1RE1LF_1RF0RE_0LD0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
