(* RRBA7_3503.v — 30 machine-checked BB(7) RRBA proofs (shard 3503) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3503_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_0RD0RG_0RE1RA_1LE0LF_1LC0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_01 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD1LG_1LE1LG_0LF---_0RC1LB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LF0LD_1RE0LC_0RF1LC_0LA0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_0LE1LF_1RA0LD_1LD1RC_1RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LE_1LE1RA_1RA0LF_0RF1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_1LA0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD0RD_1RE0LB_1LA0RF_1RC0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RG_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RG0LE_0LA1LB_1RE1RD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0RC0LE_0LD1RE_0RG---_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_10 : ~halts (TM_from_str "1RB0RB_0LC1LD_0RE0LD_1LC0RA_1RD1LF_0LG---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_11 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RC_0RE1RA_1LF0LG_1LE---_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---0RE_1RG1LA_1LC1LB_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_14 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LA1LD_1LC0LG_0RE0RF_1RD---_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_15 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG0LD_1RE1LB_0RA1RD_0LB0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LF_1LE0RA_0RC0LE_1RD1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_17 : ~halts (TM_from_str "1RB1RB_0RC1RF_1RD0LD_0LE0RA_0LA1LD_0RG---_1LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_18 : ~halts (TM_from_str "1RB1RD_0RC1RA_0RD---_1RE0RB_1LE0LF_1LD0LG_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_19 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1LD_1LC0RF_1RC1LA_0LG1RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_20 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1LD_0LE0RE_1RA0LF_1RB1LG_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_21 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC0LA_0RA1LE_0LF0LG_0LA---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC1LD_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_23 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LC_0RE0RD_1LE0LA_0RG1LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_24 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB1RD_0RE---_1LA1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_25 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_1RG0LE_0RA1LA_1LG1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_26 : ~halts (TM_from_str "1RB0LG_0LC1LE_---1LD_1LA1RF_1LF0RD_0RG0LB_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_27 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RD0LB_0RA1RC_0RG0LF_1LG0LC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_28 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RC_0LE0LF_1RC1LD_1RA1LG_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3503_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0RB1RE_0LF1RB_1RC1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
