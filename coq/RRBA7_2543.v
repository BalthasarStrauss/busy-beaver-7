(* RRBA7_2543.v — 30 machine-checked BB(7) RRBA proofs (shard 2543) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2543_00 : ~halts (TM_from_str "1RB1RC_0LC1LE_0LF1RD_1LB0RA_1RD1LD_0RF1LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1LD1RE_---0RF_0LF0LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_02 : ~halts (TM_from_str "1RB1RE_0LC0RB_1LD1RC_0LA0LE_1LF0RA_1LG1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RD1LD_1LB1RA_1RG1LF_0LB0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LF0LD_1RE0LF_0RF0RG_1LA0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_05 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD1RA_0LA1RE_0RB0RC_1LF0LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_06 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA1RF_1RA0LE_0LD1LB_0RG---_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_07 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_0LB0RA_1LC0LF_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LB1LD_1RD1RE_0RB1RF_1LG0RA_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_09 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD1RE_0RE0LE_1LF0RG_1LB---_1LG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_10 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RB0LD_0LE0LG_1LB0RA_1RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_11 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD1RF_0LE1LG_1LF0RG_1RG---_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_1RC1LG_1LC0RF_0LB1RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_13 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA1RD_1LE1LG_1LF0LF_0RC---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_0RB1LA_1LF1RG_1LA---_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD---_1LE1LA_1RG0LF_0RE0LF_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_16 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LA1RA_1RE1LF_0RG1LA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_0RG1LB_1LF1LE_1RC0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_18 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1RD0RB_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LB1RG_1LF1LC_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_20 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1RD_0RE---_1LA1RA_0RB1LG_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_21 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1RE1RG_1RA0LF_1LD1LA_1RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1LA_1RE0RE_1LA1RF_1RD0LC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_23 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RF0LD_1LE1LG_1LF---_1RA1RF_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_24 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0LF1LE_---0LF_1LC1LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_25 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LE0LD_0LB0LE_1RF1RG_1RA0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_26 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1RE0LF_1RG1RD_0RC1RG_0LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_27 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1RG_0RF1LA_0LC1LC_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_28 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB0RG_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2543_29 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0LE1RC_1LB---_0RG0LC_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
