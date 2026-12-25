(* RRBA7_933.v — 30 machine-checked BB(7) RRBA proofs (shard 933) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_933_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RE1RF_1LG1RB_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_01 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD0RG_0LE1LE_1LA1LD_---1RA_0LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RB_0LE---_0LG1LF_0LA1LB_0LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RE1LD_1LB0LC_0RB0RA_---0RG_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0LD_0RB1LA_1RB1RG_1RD1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_1LF0RB_1RA---_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_06 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1LG_1LE1RD_1LC1LF_0LA0LE_0RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_0LF0LE_0RG0LD_0RE0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_08 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LF0RD_1LE1RD_1LB1LA_1RB---_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_09 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LD0LC_1RD0RB_1RF0RA_1RG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RE1LE_1RC0RF_1LA0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_0LC0LG_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_12 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LF_1RE0RC_1LC0RG_0LE0LD_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_13 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RE0LD_0RB1LE_0RF0LF_1RA0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_14 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RE_1RF1RG_0LA0RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_15 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_0RE1LG_0RC1RA_0LG---_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_16 : ~halts (TM_from_str "1RB1LD_0LB0LC_1RD0LA_1LE1LF_---1LC_1RG1RF_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_17 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_0LF0LD_1RE1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_18 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD0LB_1LD1RE_0RF0LC_0RD0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_19 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RB_1LF0RE_1LB0LG_1RD1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_20 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_1LA1RC_0RB1LF_0LD0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_21 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RC1LA_0RF---_1LA1RA_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_22 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_0LE0LG_0RF1RA_0RA---_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0LA_0LA1LA_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_25 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1RC0RE_0LF0LD_1LG1RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_26 : ~halts (TM_from_str "1RB1RA_1LC0LD_1LG1LD_1LE1LF_1RE0RA_0RE0LB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_27 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LB_1RE0LG_---1RF_1LB1RG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_28 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RD_0RF0LE_0LD0LD_1LG1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_933_29 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD1LE_1RC0LB_0LG1RF_1LB0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
