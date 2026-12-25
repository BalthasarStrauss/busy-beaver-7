(* RRBA7_849.v — 30 machine-checked BB(7) RRBA proofs (shard 849) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_849_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LG0LE_0LF1LA_1RG---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RG_0RD1RE_1LF1RB_1LC1LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_02 : ~halts (TM_from_str "1RB1RF_0LC1RE_---1LD_0LE1LF_0RF0RA_1LG0LB_1RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RA_1LA---_1LF0RA_1RA1LD_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LF1LD_1RA0LE_0LC1RB_0RF0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_0RB0LE_0LF0RF_0RD0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_---0LD_0RE0RF_1LA1RE_0RG1LB_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_0LE0LB_0RF0LC_1RG---_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_08 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0LE0LC_1RF1LC_1RB0RA_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RG_0LE0RG_0LF0LC_1RE0RA_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_10 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_0LB0RF_0RD1RB_1RG1RA_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RG_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_12 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0RD_0RE1LA_1LB1RE_0LG0LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RF1LA_1RA1RE_0LF0RC_---1LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_14 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA0LC_0RE0LE_0LF0RB_1LG0LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_15 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LD_1RD0RE_1RF0LA_1RA1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_16 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_---1LB_1RA1RG_1LC0RG_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_17 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1LA_---0RE_1LF1RF_1LC1RA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_18 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RF0LF_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_19 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1RC0LF_0RG1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LF_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_21 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_1RG0RF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_23 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_0LE1LG_1RF---_0LG0LD_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_24 : ~halts (TM_from_str "1RB0RB_0RC1LB_0LD1RF_1LE1LG_---1RC_1RC0LD_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_25 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_26 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LD_1RD0RE_1RF0LA_1RG1RA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_27 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_28 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD1RA_1LE0RC_0RF0LA_---0RG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_849_29 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LF1RD_1LA---_1RF0LG_1RC1RE_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
