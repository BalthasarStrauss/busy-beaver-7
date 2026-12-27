(* RRBA7_2544.v — 30 machine-checked BB(7) RRBA proofs (shard 2544) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2544_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_0RE1LC_1RA1RC_1LB0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE1RD_1RE0LE_0RA1LB_---1RG_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RE_1RA1LC_---0RF_1LG1RF_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB1LD_0LA1RF_1RB1RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1RF0LE_0RE1LB_1RA0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_05 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0LD_1LB1RA_0LF0RC_0RG0RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_06 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RB1LE_1RC1LC_---0LB_0LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_07 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LE1LD_1LC0RB_0LF1RE_1RA1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RC_0LA1RG_1LF---_0LG0LF_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_1RB0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RG---_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LA_1LG1RE_0LF1RB_0LA1LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1RB1RE_0LF1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LA1RE_0LF1RB_0LG1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_15 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RG_0LA1LE_0LC0LF_1RC---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_16 : ~halts (TM_from_str "1RB1LB_1RC1LE_0RD1LA_1LB0RF_1RG0LB_1RF0RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_1LD1RG_0RA1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_18 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0RG_1LE1RC_0LA1LF_1LE---_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_19 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RF1RC_0RA1RF_0LA0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_20 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LE_1LG1RC_0LD1RF_1LB0RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_21 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RD_0RB0LE_0LA1RD_1RG0RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_22 : ~halts (TM_from_str "1RB1LD_0LC0LA_1LA1LC_0RE0LB_1RB1RF_0RA1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_23 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA1RC_---0LB_1RG0LF_0RE1LB_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_24 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LF0RE_0RB1RE_1LG0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_25 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RA_1LE0RF_0RG0LA_---0LD_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_26 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RE_1LF0LE_0RB1LC_0RE1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_27 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RF_1LC1LE_1LD1LA_1RG0RE_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_28 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD1LB_1LE0RG_1RA1LF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2544_29 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LB_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
