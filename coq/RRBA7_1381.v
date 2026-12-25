(* RRBA7_1381.v — 30 machine-checked BB(7) RRBA proofs (shard 1381) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1381_00 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0RB0LG_0LA0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RB0LA_0LC1LF_1RF0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF1LE_---0LF_1LG1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_03 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0RD_1LE0RD_1LF0LA_0LE1LG_1RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_04 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LB1RD_0LB1RC_1LB0LF_0LA1LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_05 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LE_1RE1RA_1LF1LD_1LG0RC_0RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_06 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE0LG_1LB1RE_1LD0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LE0LF_1RB1LF_0LC1RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_0RE0RC_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_1RD1RE_1LF0RE_1LG1LA_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_10 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RF---_1RG0RG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LA_1RG1LE_0RB1RC_---0RG_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LG_1LD1RF_---1RA_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_13 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_---1RG_1LG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LF0RD_1RE---_1LF0RC_0RG0LE_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_15 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RG1LD_0RB0LC_0LF---_0RF1RA_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_16 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LG1LA_1RF1LE_1RA---_1LG0RF_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RC_0LE---_0LF1LC_0RG0RA_1RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_18 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RE_0RA1LB_0LD1RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_19 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG0RE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_1RA0LC_1RA0LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_21 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_---1LE_0RB1LF_1RA1LB_0LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_22 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LG_1RD1LE_1LF1LA_0LD---_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_23 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_0LE1LD_1LA1RG_0RG1LA_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_24 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_25 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RE1LD_0RA0LF_1LF1RA_0LA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_26 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RE1LE_0LC0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_27 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RC0LD_0RB1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_28 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RF_0RB0RE_0LE0LF_1LA---_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1381_29 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE0LD_1RA1LC_1LA1RC_1RB1RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
