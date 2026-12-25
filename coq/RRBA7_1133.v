(* RRBA7_1133.v — 30 machine-checked BB(7) RRBA proofs (shard 1133) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1133_00 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RB1LD_0LB0LG_---1RF_0RA0RF_0RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_01 : ~halts (TM_from_str "1RB1RB_1RC1RD_0LB---_1LE1RG_0LF0LE_1RF0RB_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RC0LD_1LE0RG_1RB0LF_0LC1RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_03 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RG_1LB0RA_1LD0LC_0LB---_1RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LF1LD_1LE1LG_0RA0LC_1RE0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_05 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RD_1RG0LB_0RA1LD_0RC---_0RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RF_1LE1RG_0LD0LA_1LF1LA_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_07 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_1RE0LC_1LF1RC_1RD1LG_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_08 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RC_1LF1LE_1LA0RE_0LC1RG_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_09 : ~halts (TM_from_str "1RB---_1LC0RB_1LG1LD_1RD0RE_1LB0RF_0LB0RG_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_0RB1LF_1LF0LG_1RB0LC_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_11 : ~halts (TM_from_str "1RB---_1LC1LE_0RE0LD_0LC1LB_1RA0RF_1RA1RG_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_12 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_0RD1LE_1LB0LC_1RB1RF_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_0LF1LE_1LG1LA_1RC1LB_0LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_14 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RA_1LE0LE_0LF0RG_0RG1LD_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RD1RE_1LC1RF_---0RG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_16 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LD0RB_1LF0LE_0RC---_1LE1LG_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LG0LE_0RB1LA_1LA---_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_18 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LC1LD_1LE0RF_1RF0LA_---1RG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RG_1LA1RA_0RE1LF_0LA1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF---_1RG0LC_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_21 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA1RF_0RA1LD_1RC0LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_23 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RB1LA_1RE0LC_1RB1RG_1RC1LC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_24 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE---_0RG1LF_0LA0LD_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_25 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RC1LD_1LE0RF_1LF---_0LC0RA_1LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_26 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LC_0RF1LB_1RF0LC_1LC0RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_27 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LB1LF_1LA0RA_---0LG_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_28 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LD_1LE1LF_1LA0RA_---0LG_0LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1133_29 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_1RF1LF_0LG1LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
