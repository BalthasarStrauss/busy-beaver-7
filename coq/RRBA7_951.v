(* RRBA7_951.v — 30 machine-checked BB(7) RRBA proofs (shard 951) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_951_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LC0LE_1LF1LD_0RG---_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_01 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LE0RD_1LE1RG_1LA0RB_1RC0RE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LE0RC_1LC1LF_0LG0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_1LE0RA_1RA1LF_0LD1LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1LE1LF_0RA0LF_1RC0LG_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LD_1LE0LF_1LA0RE_1LG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE1LF_1LF0RG_0RB1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_07 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_0LE1LG_0RF---_1RG0LA_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_08 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RD1LD_1RE0LB_---1RA_1LB0RA_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1LA_0RB0LC_1RA0LB_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LF0LD_1LE1LG_1RF1RB_0RF0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LA0LD_1LE---_0RB0LG_1LD1RA_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LA_1LE0RF_1RF1RG_1LB0RE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_14 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_15 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RC0RD_1RE1LG_0LB0LA_1LG---_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_16 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB0RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_17 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LG_0RE0LD_1RF1LA_0RC---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_18 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF0RD_0RE---_1LF1RE_0RE1LA_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_19 : ~halts (TM_from_str "1RB0LC_1LC---_1LD0LD_1LE0RF_1RD1RC_1RG1LB_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_21 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1LE---_1RE0LC_0RA1LE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_22 : ~halts (TM_from_str "1RB---_1LC0LF_1LB1RD_0LC1RE_1LF0RD_1LG1LE_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_23 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1RA_1LE1LF_---0LD_0RA1LA_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_24 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1RC1LE_0RA0LB_1RE0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_25 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RC0LF_0LC1RB_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_26 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_1RE0LG_1RA1RF_1LD1RD_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_27 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RE_1RC1RF_1LA---_1RD0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_28 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LG0LD_1LA1LE_1LD0RF_0LB1RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_951_29 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RG0LD_1RE0LF_1RA0LF_---1LC_1RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
