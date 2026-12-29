(* RRBA7_3449.v — 30 machine-checked BB(7) RRBA proofs (shard 3449) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3449_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---1LG_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LD_0RF0RE_1RD1LC_1LA1LG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1RD_0RB0RF_1RE1LC_0RG1RD_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_03 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RG_0LE1LF_1RA0LD_1LD1RC_1RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD0LE_1LE---_1LA1LF_0RB0LG_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_1LB1LE_0LC0LF_0RD0LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_06 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LE_0LE---_1LF0LC_1LG0RE_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LF0RA_1RE0LB_0RB1RD_0RG0LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_08 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RG_1LE1LD_1RA0LA_0LC0RC_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_09 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RF_1LE1LC_1RD1LA_0LG1RC_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_10 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RE_0LF1RG_1LA---_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_1RC0LG_1LC0RF_0LB1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RG_1LA0LE_0RC1RE_1LC0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1LE_0LC1LD_1LF0RD_0LG0LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_14 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---0RE_0RF0LA_1LE1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_15 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LD0RE_0LB1LB_1RG1RF_0LA1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_16 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LC1RD_0RF0LB_0LA1LD_0RC0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_17 : ~halts (TM_from_str "1RB1RC_1LA0RE_0LF0LD_1LB1LD_---0RF_1RA1RG_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_18 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1LD1RF_1RE0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_19 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LG---_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_20 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RG1LD_0RF1LE_1RA0LD_1RF0RA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_21 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_---1LE_0RG0LF_0LG1LG_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF0LF_1RA0RD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_23 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_0LE1LB_1RC---_0LG0RD_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_24 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1LD_0LC1RB_1LF0RD_1LG0RB_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_25 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RF_1LE0RG_0RA1LF_1RC0LE_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_26 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RE1LD_1RE---_1LA1RF_1LB0RG_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_27 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1RD_1RA1LE_0LA0LB_1RG---_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_28 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LA0LE_1RF1RB_1RG1RE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3449_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1LB0RE_0LC0LG_0LG---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
