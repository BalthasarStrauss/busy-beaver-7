(* RRBA7_2330.v — 30 machine-checked BB(7) RRBA proofs (shard 2330) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2330_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE0LF_1LD1RG_1LA1LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_01 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RD1LB_1RF1LE_1RG0LD_0RA0RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LF_0LA1RG_0LF---_1RG1LG_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RF1LD_1LE1LB_1RF1LF_0LE0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_04 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF1LC_---0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_05 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0LD1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0LD_1RE1LB_1RA1RA_---0LB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_1LC0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_08 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RG_0RF1LE_1RA0LD_1RF0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0RE0RA_1LA---_1LG1LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_10 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LF_1RE0LG_0RA1RB_---1LG_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_1RF1LA_---0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF1RA_0RD1LA_1LA0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_13 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_0RF1LF_1LG0LE_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_14 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RE_1RB0LA_1RD1RG_1LC1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_15 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_16 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD0LE_1LC1RA_---1LF_0RG1LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_17 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RE_1LA1RG_1RC0LF_0RA1LE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_18 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RA_1LE1LB_0LF1RC_1RB1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_19 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD---_0RB1LA_1RA0LF_1RC1LD_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_20 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA1RG_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_21 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LD_1LE1LG_1LF1LA_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_22 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0LE_1RA0LE_0RA1LF_1LG0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_23 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RB1LD_1RE0LF_1RA1RA_---1LC_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LE_0LG0LF_---0RA_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_25 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RG1RE_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_26 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LD1LB_1LE0RG_1LF1RF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_27 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1RE0LC_1RG1RD_0LC0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_28 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RC1LD_1LE---_1RF0LB_0LD1RG_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2330_29 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE1LG_0RE0RF_0RD1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
