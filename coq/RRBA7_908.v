(* RRBA7_908.v — 30 machine-checked BB(7) RRBA proofs (shard 908) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_908_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE1LC_1LF0LD_1RB0RB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LC1LG_1RF1LA_1RA---_0RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_02 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RB_1LE0LF_1RF0LC_0LE0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_03 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RE_1RE0LF_0RB0RD_0LA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_04 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD---_1RE0RA_1LF1RD_0LB0LG_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_05 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_1LC1LF_0RC0LC_---0LG_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1RD_0LE1LB_1LF1LE_0RA0LG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_07 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1LC_1LE0RE_0RF0LC_0LG1RG_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0RF0LC_1LE0RB_1RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_09 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LA1LB_0RG1RF_0LG0RD_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_10 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LE1LB_1RF0RG_---1RG_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RB_1LE0LA_1LA1LC_1RG0LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB0LG_0RB1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RA_1RA1LB_0LD1RC_0LG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_14 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD1RG_1LF0LE_1LA1LF_0LB1RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_15 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RF0LD_0RE1LA_0RB1RD_1RB---_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_16 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RD1RA_1LE1RC_1LB0LD_0RG1LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_17 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1LD_1LE1LG_0LF---_0RA0RF_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_18 : ~halts (TM_from_str "1RB0RC_0RC0RB_1RD0RA_1LE1RE_1LG0LF_0LD---_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_19 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0LF_0RE1LE_0LC0RG_1LC0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_20 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LD_0RB1LE_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_0LG0RD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_22 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LD1RC_0LA0RB_1RE0RC_0LG1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_23 : ~halts (TM_from_str "1RB---_0LC1LF_0RE0RD_1LB1RD_1RC0LB_1LG1LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_24 : ~halts (TM_from_str "1RB---_0LC1RE_0RE1LD_1LA1LF_1RB0LC_0LG1LE_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_25 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RA_0LE0LF_0LF1LD_1LB0LE_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_26 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1LG1LE_0LC0LA_0RC0RG_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_27 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LB1RD_0RG1RF_1RB0RD_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_28 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RA_1RE---_1LE0LF_0RE0RG_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_908_29 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RE_0LA0LB_1LB1RE_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
