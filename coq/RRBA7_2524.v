(* RRBA7_2524.v — 30 machine-checked BB(7) RRBA proofs (shard 2524) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2524_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LC_1LA1RE_---1RA_1RA0LG_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_01 : ~halts (TM_from_str "1RB0LD_1LB0RC_0LB0RD_1RE1RC_1LF---_1LG1RF_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LF_1LE0RA_0RF0LE_1RD1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LA1LD_1LE0LC_1LF0LG_1RG0RF_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_0LG1RC_1RF0LC_1LA0RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_1LC1LD_1RA0RF_1LG0RE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_06 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD1LA_---1RE_0LB0RF_1RG1RC_0LG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LC_1RG1RF_1LA1RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_08 : ~halts (TM_from_str "1RB1LB_0RC0LA_0RD1RC_1LD1LE_1LA1LF_---0LG_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB0RA_0LA0LE_1LD0RF_0RG0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_1RE0LD_1RA1RC_0LG0RB_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_11 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RC_0RE1RA_1LF0LG_1LE1RF_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_12 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0RC_0RE1RA_1LE0LF_1LC0LF_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_13 : ~halts (TM_from_str "1RB---_1LB1RC_0RG1LD_1RF0LE_1LF0LF_0LC0RC_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RG_1LE1RA_0LF0LB_0RC1LF_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_15 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_0LF1RA_---1LG_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_16 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LA0RG_0LD---_1RG1LC_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0LE1LA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_18 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RE_---1RB_1LB1RF_1LA0RA_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_19 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD0LE_---1RE_1RF1LG_1LE1RG_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_20 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RF_1LE1LD_1LB0RA_---1RG_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_22 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RA_1LE---_1LD1LF_1RF0LG_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_23 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RA_1LD1LE_1RE0LF_1LB0LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_24 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LB0RD_---1RC_1LF1LE_0RA1LG_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_25 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LA1LD_1RE1LG_---0LB_0RA0LG_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_26 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LD0LC_1RD0RA_0RG0RF_0LB1RA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_27 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_0RB0LD_1LF0RG_1RG0LA_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_28 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LA0LD_1LE0RG_1RA0RE_1RD1RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2524_29 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE1RG_1LD1RB_1LF1LA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
