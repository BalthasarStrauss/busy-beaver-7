(* RRBA7_910.v — 30 machine-checked BB(7) RRBA proofs (shard 910) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_910_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LA_0RC0LE_0RF1LG_0RD0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RD_1LE0RE_0RF1LF_0LG1RA_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_1LB1LE_0LG0RF_1RA0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LF_1LC0LE_1RB0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0RD_1LE1RD_0RC1LF_0LA1LB_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LB_1RC---_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_0RF0LB_0RE0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_0RD1RB_1LE0RB_1LF1RD_0LE0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1RE0RD_1LF1RE_0LA1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_09 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD---_1RE1LG_1LF0RA_0RC0LF_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_10 : ~halts (TM_from_str "1RB0RB_0LC0RF_1LD1RC_---1LE_1LA0LF_1LE1LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RF1LD_0LE1LG_0LB1LE_1RB0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC0LC_1LE0LB_1RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_---1LD_1RE1LE_0RA0LB_1LG0LG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1LB_1LE0LG_0RA0LC_0LD0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE1LE_1LC0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF1RA_0LA0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_17 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RG_1RG1LE_0LF---_0LD0LC_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_18 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_0LF0LD_1RC1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_19 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RC_1LG1LA_1LB0LD_0RB1RF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_20 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_0RE0LC_1LE1RA_0RG---_0LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_21 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RE1LF_0RB0RA_1LG0LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_22 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF0LC_0RA0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_0RG1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_24 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RE0RD_1RC0LA_1LA1RA_---1LG_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_25 : ~halts (TM_from_str "1RB0LG_1LC1LE_---0LD_1LA1LE_1LD0RF_0LB1RE_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_26 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_27 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LE1RD_0RB1RC_1LA1LF_0LG0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_28 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RD_1LE1RD_0LA1LF_1LG0LE_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_910_29 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LE_0LA0RB_1LA0LF_1LG0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
