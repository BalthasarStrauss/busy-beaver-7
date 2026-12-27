(* RRBA7_2542.v — 30 machine-checked BB(7) RRBA proofs (shard 2542) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2542_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1RE0RF_1RA0LC_1RE1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1RF0LA_1RA0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1RB_1LD0LE_0LF1LF_1RF0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_03 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0RG_1RE0RA_1LC1LF_1LE1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_1RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_06 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RF_1LD1LA_0RB1LB_1RG---_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1LA1RA_0LA1LF_0RC0LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_---0RC_1LA1RA_0LA0LG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1RA---_1RF0RF_1LA0RA_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1RA---_1RF1LD_1LA0RA_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LB_1LA0LE_---0LF_0RF0RC_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_12 : ~halts (TM_from_str "1RB0RB_0RC0RE_1RD---_1LE1LD_1RA0LF_0LG0LD_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_13 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RE0RD_1RF0RE_1LD1RA_---0LB_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LC0RD_1RF1LE_0LF---_1LG0RB_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_15 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_0RF0RB_1LD---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_16 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE0LC_1RF---_0RG0LC_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_17 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RF1LC_0LB0LA_---1RG_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_18 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_19 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LF0RC_1LE1LC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG1RE_0LF0RC_1RA1LC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_1LC1RE_0RC1RB_0LA0LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_23 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RG1LA_1RC1LE_1RF0LD_---1RE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_24 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RC_0LE0LF_0RG0LA_1LB1LE_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_25 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RF_1LA1RC_---0LF_0LG0RB_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_26 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0LE_0RC---_1LA0RG_0LC1LE_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_27 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_0LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_28 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0RD_1RF1RE_0RD1RD_1LA0LB_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2542_29 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LD_0LE1LB_1LA---_0RG0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
