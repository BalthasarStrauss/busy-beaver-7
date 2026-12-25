(* RRBA7_868.v — 30 machine-checked BB(7) RRBA proofs (shard 868) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_868_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE0LD_0LB0RD_1RF0RA_0RC1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LE_1LF1LC_0LD0LG_1LG---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LF0LC_0RC0LD_1RF0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_03 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0RA_0RB0LF_1RC1LG_0LD0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0LD_0RD1LE_1LB0LC_1RB1RF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1RC_1LF1LE_0RB0LD_0RF1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0RE0LA_1LB0LG_0LA0RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_07 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA0RG_0RF1LF_1RG0RE_1LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LG1LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1RA_---1LE_1LA1LF_1LG1LE_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_10 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0LE_1LE1LA_0RF0LG_1RD1RF_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_0LE0RF_1RF1LC_0RA---_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_12 : ~halts (TM_from_str "1RB1RD_1LC0LC_---0LD_0LE0RA_1RE0RF_1LG1RF_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RE0LB_0RA1RC_1RA---_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_14 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD1RF_0RC0LE_---1LB_1LE0RA_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_0LF0RE_0RB---_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_16 : ~halts (TM_from_str "1RB0RB_0LC0RE_---0LD_1LA1LF_1RA1RG_1LD0RD_0LF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_17 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG0RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_0LE0LC_0RB0LG_1RF0RA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_19 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE0LE_0RA1RB_---1RG_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_20 : ~halts (TM_from_str "1RB0RE_0LC1LD_1RA1LB_0RA1LB_---1RF_0RG1RA_1RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE0LG_0RE1LF_0RB---_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_22 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD0LG_1RE1RD_1RF---_1LA1RC_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_23 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LD0RC_1LE1LG_1LF0RB_0LD0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_25 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE0LD_1RA1LA_0RF1LG_1RG---_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_26 : ~halts (TM_from_str "1RB0RE_1LC1LF_---1LD_0RA0LB_1RA1RE_1LG0LA_0LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_27 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RE1LD_0RA1LC_1LA0RF_---1RG_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_28 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0LD_1LE0RA_---0LF_1RA1LA_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_868_29 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD1LE_1LC1RF_1LA1LG_1LD0RF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
