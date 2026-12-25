(* RRBA7_1960.v — 30 machine-checked BB(7) RRBA proofs (shard 1960) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1960_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LC1RD_1RG1LE_0RF1LA_1RF0RB_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RD_1LA1RA_0LB1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1RD_0RC0RE_1LA1RA_0LA1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE0LD_1LC1LA_1RA1LD_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_04 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RF_1LB1RD_0RA1LF_0LG0LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1RB1RE_0LF1RB_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1RC1RE_0LF1RB_0LD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_07 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RG_0LA1LE_0LC0LF_0LG---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_08 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RG_0RA0LE_1LA1LF_1RA0LE_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_09 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_0RG0RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_10 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_1LE---_1LF1LA_1LB0RA_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_11 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LF_---0LE_1LC1LG_0RE0RA_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_12 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1RD_1RE0LF_1LC1RC_---1LG_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_13 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_0LE0LA_1LB1RF_0RG0LC_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RG0LD_1RE0LF_1RA1LA_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_15 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RA0LD_1LE1RC_1RA1LF_0RD0RC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_16 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RG0RF_---0LD_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_17 : ~halts (TM_from_str "1RB---_1LC1LE_1RB0RD_1RG1RE_1RF0LF_1RD0LB_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_18 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RD_1LE1RA_0RC1LF_1RB0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_19 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD1LE_1LA1RA_1RD0LB_0RG0RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_20 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_0RF0LB_0RG0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RD_1LE1RF_0RD1LA_0RG0RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_22 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LD_1RE0LF_0RB1RD_0RG1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_23 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_1LE0RB_1LF1LD_1RE1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_24 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RF_1LE1RB_1RF0LB_1RG0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_25 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RF_1RA0LE_0RA1LD_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_26 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD0RA_1RA0LE_0RB1RF_0LF1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_27 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD0RG_0RE1RE_1LE0LA_0RF1RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_28 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RG_0LE1RF_1LE1LA_---0RB_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1960_29 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC0LE_1RF0LF_1RD1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
