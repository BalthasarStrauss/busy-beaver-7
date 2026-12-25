(* RRBA7_133.v — 30 machine-checked BB(7) RRBA proofs (shard 133) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_133_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_1RB0RA_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_01 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA1LB_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0RE0LA_0LF0RG_0RA---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_0RD0RE_1LA1LE_1RC0LF_1LB1RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RB_0LA1RF_0LB0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RC1LD_1LA---_0RB1RB_1RG1LC_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RD0RB_1LF1RB_1RC0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_07 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1RA_1LE0RC_0RF0LA_---0RG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_08 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD1RE_1LC1LA_1LB0RF_0RE0LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1LE_1LD0RF_0LB1RE_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_10 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RF0LD_0RD1LE_1LB0LC_1RB1RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_11 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RG0LD_1LE1LF_1RC---_1LB0LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_12 : ~halts (TM_from_str "1RB1RB_0RC1RD_1RD0LE_1LC1RE_1RA0LF_---1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_13 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0RG_0RF0LE_1RA0LC_1RE1RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RF0LD_1LA0LE_1RC1RB_1LG1LF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_15 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0LB1LB_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_16 : ~halts (TM_from_str "1RB1RE_0LC0RG_---1LD_1RA0LF_1RD1LB_1LA0LC_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_17 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RG1LD_0RB0LE_1RF0LC_1RA0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_18 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RD0RB_1LE1RF_1RA1LC_0RG0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_19 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RF0RB_1LE1RC_1RA1LC_1LD1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_20 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RF1LD_0LE0RA_1LA1LG_1LE0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_21 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0LE0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_22 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1LE0LB_1LB0RA_---0RA_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_23 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1RA_1LE1LF_1RC0LD_0RA0RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_24 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RF_1LE0LD_0RA0LC_0LA1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_25 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RD_0LE1RC_0RC1LF_---0LG_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_26 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LB1LF_1LA0RE_1LG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_27 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_28 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_133_29 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LG0LD_0RE0LE_0RA---_1LB1RF_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
