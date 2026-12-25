(* RRBA7_1955.v — 30 machine-checked BB(7) RRBA proofs (shard 1955) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1955_00 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE0RC_1LF0LG_1LC0RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_01 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD1RC_0RB1LE_0LA0LD_0RB0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_02 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LB0LD_1LA1RG_1RE1RF_1LC0RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE0LD_1LA1RG_0LC0LF_1RA0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RD1LB_1LE0LG_1LA0LD_1LD1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_05 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LA0LC_1LE0RD_1LF0LA_1LG1LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LE0LF_1LB0LC_0RF1RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_07 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LG0RD_1LE1RD_0RG1LF_0LA1LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RA0RD_1LE1RD_1LF1LG_0RD---_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_0RD0RA_1LB1RE_0RB---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_1RD0LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_11 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1RE0LG_1RA0LB_1RE---_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1RD0RB_0LB1LF_1RA---_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_13 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RC_1LF0LE_---0RA_1LG1RE_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_14 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RE_1RE1LG_1LA1RE_0LD0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_15 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_0RE0LB_1RF---_0LA0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_16 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RF0LD_0LE1LE_1LF---_1LA0RG_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_17 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RB1LD_1RE0LA_1RA1RF_1LD1RD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_1LE1RG_0LF0LE_0LA0RB_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_19 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RC0RD_1RE0RC_0LB0LA_1LG---_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_20 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LD0RF_1RA0LE_1LF1LD_1RC1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_21 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RF_0RD1LE_1RA0LB_1RA1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_22 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LB1LD_0RA1LG_1LB1RF_0RA1RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_23 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RD_1LE0LB_0RB0RF_1RA1LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_24 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD0LB_1RE1RD_1RG1RF_1RC---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_25 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RA_1RE0LC_1LF1LC_0LB0LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_26 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0RF1LE_1LB0LD_1RC1RA_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_27 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0RD_1RC0RG_0RF0LB_0LB0RA_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_28 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LG_0LD0RF_0RA1RC_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1955_29 : ~halts (TM_from_str "1RB0LB_1RC1LC_0LD1LF_---0RE_1LF1RE_1LG1LA_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
