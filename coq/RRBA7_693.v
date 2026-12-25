(* RRBA7_693.v — 30 machine-checked BB(7) RRBA proofs (shard 693) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_693_00 : ~halts (TM_from_str "1RB1RA_0RC0RB_0RD1RG_1LD1LE_1RA0LF_---1LG_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_01 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_1LE0RD_0LF0LB_1RA0LC_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LF0LE_0RG1LF_0LA1LB_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_03 : ~halts (TM_from_str "1RB0LC_1LA0LA_0RD1LC_1RE0RE_0RG0RF_1LB1RF_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_1RE1LF_0RD---_0RB1LA_1LF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_05 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1RA_0RC0LE_1RA0LF_0LG0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE1LD_1LB0LC_0RE1RA_1RG1RE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_07 : ~halts (TM_from_str "1RB1LD_0LC---_0RC1RD_1LE1RF_0LC1LF_1LG0RD_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_09 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0LD_1RE0LF_0RF1RD_0LG0RB_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_10 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0RE1LE_1RA0LF_1RC0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE1RF_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_0LA0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_13 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_0RA1LF_1LG---_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_14 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE0RD_0RF1LB_0RA1RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_15 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RB_0LE0RG_1RA1LF_0LD0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_16 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE0LG_1LC0LE_0LC1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_17 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LB_1LE0LG_0RF0LC_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE1LG_1LB---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_---0RA_------") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_20 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RF0LE_0RG1RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_21 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA1LD_1LE1LF_1RF1RC_0LE0RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_22 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LG_1LE1LD_0LF0LC_0RG1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0LG_0RE---_1LE1LF_0LA1LG_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_24 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RE_---0RE_1LF1RE_0LB1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_25 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_1RB0LC_1LF1LG_1RG0RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_26 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_1LE1LB_0LA1LD_0LG1LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_27 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RE0LD_1LA1LF_1LD1RC_---1LG_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_28 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB---_1LF0RA_1LG0LE_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_693_29 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LA_0RG1LE_1LF1LB_1LD1RF_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
