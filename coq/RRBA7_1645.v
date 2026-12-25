(* RRBA7_1645.v — 30 machine-checked BB(7) RRBA proofs (shard 1645) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1645_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD---_1LE0RE_0LB1RG_0LA1LD_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_01 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LG_0RE1RA_1RF0LA_1LG0LC_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1LE_0RB0LA_---1LG_0RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_03 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_0LB1RA_1RF1LE_1LG1RC_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0RD_1RE1RD_1LB1RA_---1LG_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_05 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1RE1LF_1RB0RA_0RG0LG_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_0LE0LD_0RF1LE_0RG1LC_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RC1RD_1LE1RF_1LE1LF_1LA0RD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD0LG_1RE---_1RB0LF_1RF0RC_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_09 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LE1LA_1RF0LG_0RC---_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RG---_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE0RD_1RC0RF_0RA0LB_0LF1RD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_12 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LD1LD_1RA0LE_1LF1LG_0RB0LF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_13 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0RD_0RA1RE_1LF1RC_0LG0LF_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_14 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LF_0RE1RD_1LB0RF_1LG0LC_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_16 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_17 : ~halts (TM_from_str "1RB0LD_1RC0RC_0RD---_1RE1RA_1LF0RD_0RC0LG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_18 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RC_1LA0LG_0RA1LD_---1LB_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_19 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_0LE0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_20 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_---0LE_1LA1LB_0LD0LB_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_21 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LF_1LE0RD_1LG0LA_0RD0LA_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_1RE1LG_1LF---_1LA0RF_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE1LG_1LF---_1LA0RA_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_24 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RG_0LF0LD_0LA0LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_25 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE0RD_0RC1RD_1LA0LC_0LC0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_26 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LF1LD_1LE0RB_1RA0LG_0RF1RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_27 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF1RB_0RG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_28 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1LE---_0LF0LC_0RA1LE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1645_29 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_0LE0LB_1RF0LC_1LG---_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
