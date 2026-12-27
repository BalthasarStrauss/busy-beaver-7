(* RRBA7_2560.v — 30 machine-checked BB(7) RRBA proofs (shard 2560) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2560_00 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1LE1LB_0LA1RC_---1RE_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LF_0LC1RB_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_02 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD1LE_1LE---_0RG0LF_1RA0LC_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_03 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RE_1RE---_1LE1LF_1RG0LF_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_04 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA0LF_1LG0RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_05 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF1LC_1LE0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_06 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF0LC_0RA0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_07 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RA_1LE1RE_1RA0LF_1RE0LG_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_08 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LG1RD_1RA0LE_0RF1LD_1RF0RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_---0LD_1RE0LB_1LA1RA_0RG1LD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RG0LD_1RE0LF_1LB1RA_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_11 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1RF---_0LC0RA_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_0RD---_1LE1RE_1RA0LF_0LG0LA_0LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1LG_---1RE_1RA0LF_0RA1LG_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_14 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD1RA_1LD0LE_---1LF_0RB0LA_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_15 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LE_1RC0RA_1RF0LF_1RA0LC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_16 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LD1LG_1LE0RA_1LF0RA_1RD0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_17 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE1LA_0RA0RE_1LF1RD_0LG1LE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_18 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0LD_1RC1LE_0RB1LC_1RD1RC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE1RG_0RD1LF_1RA0LE_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_20 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LE1LD_1LC---_1LF0RA_1LG0RA_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_21 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1LG1LA_1RC0RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_22 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LA1LC_1RA1RC_1LD0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_23 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0LE_1LB1RG_1LF1LC_1RA0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_24 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0RA_1LE---_0RB1LF_1RA0LE_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_25 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RA_1LE1RG_0RB1LF_1RA0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_26 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1LE0RE_1LF0LD_0LB0RC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_27 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_1LC0RA_1LB1LC_0LC1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_28 : ~halts (TM_from_str "1RB---_1LC0LA_1RF1LD_1LE0RF_0LB1LB_0LD0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2560_29 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RE1LG_1RF1RB_0RB1RC_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
