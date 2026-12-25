(* RRBA7_878.v — 30 machine-checked BB(7) RRBA proofs (shard 878) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_878_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LF0LD_1LE1LG_1RE0RA_---1LD_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LF_---0LE_1LC1LG_0RE0RA_0LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_02 : ~halts (TM_from_str "1RB1RB_1RC1LD_0LB1RG_---0LE_1LF1LG_0RA1LB_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_03 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA---_1LE1RG_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RG1LD_1RD0RA_0LF0RD_1LD1LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_06 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LG1LD_1LE---_1RA1LG_0RA0LE_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0LA_1RG0LE_0RE1LB_1RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_08 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_09 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_0LG0LE_0RE1LF_1RB1LG_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_10 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RE1RA_1RF0LG_0LB0RC_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_11 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB1LF_1LF0RB_1LC1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_12 : ~halts (TM_from_str "1RB---_1LC1LE_0RB1LD_1LB0RE_1LA1RF_0LG0RD_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LG0RB_0LE1RC_0LF1LE_1RC1LC_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LF1LC_0LG1LF_0RG0LA_1LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_15 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LF1RD_1LD0RE_---1LF_1LA0RB_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_16 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD0RF_1LE1LB_0LA---_1LC0RG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_17 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_1LE1RD_1LF1LC_1RF1RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_18 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LE_1LA1LD_0RB1LC_---1RG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_19 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RB_0RG1LF_0LA0LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_20 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_0LG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_0LG0LA_1LA1LC_0RD1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD---_1LE0RB_1LA1RA_1RA0LG_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_23 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD0LF_0RE1RE_1LC1RC_1LA0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_24 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RF0LA_1RB1RA_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_25 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RC_1LE0LG_1LF1LG_0RB1LD_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_26 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_0LE0RG_0LG1LF_0LB1RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_27 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LB_1LE1RD_0RG1LF_1LC1LG_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_28 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RF_0RC0RE_0LE0LC_0LA0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_878_29 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RD1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
