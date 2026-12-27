(* RRBA7_2529.v — 30 machine-checked BB(7) RRBA proofs (shard 2529) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2529_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1RE_0LE0LF_1LG1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_---1LE_0RG0LF_0LG1LG_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LA1LE_0RG0RF_0LB1LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0LF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LG---_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_05 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1RD_1RA1LC_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_06 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RD_1LE0RE_1RG1LF_0LA0RD_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RD_1LF0RE_1RG1LF_0LA0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RF_1LG1LE_0RF0LD_1RA0RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_09 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD0LA_1LE1RF_0RD1LB_0RG---_0RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1LA1RA_1LC0LF_0RA0RE_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_0RG1LB_1LF0RB_1RC0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_12 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RD0LB_1LB0RC_0RE0RF_1RG1LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RG1LA_1RA1LD_1RE0LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LA_---1LC_0LF1LF_1RC1RG_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_15 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RD_0RE0LG_0LF1RF_1RC0RA_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_16 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RD_0RE0LG_0LF1RF_1RC0RA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_17 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE1RG_1LA0RB_1LD0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RG_0LA0LE_0RG1LE_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB1RD_0RE---_1LA1RA_1RE1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_20 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0RE---_1LA1RA_1RF1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_21 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RE_1LE0RG_1LB1RB_0RB0RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_22 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RA_1LE1RG_0RG0LA_---1LE_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_23 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1LA_1LE1RA_0LG1LD_---0LE_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_24 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RC_0LB0RB_0LA0LC_0LG1RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_25 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD1RD_0RC1RE_1RA1LF_---1LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_26 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_0LB1LC_1RA0RB_0LG1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_27 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_28 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0LD_1LA1LE_1LF0LD_1RD0LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2529_29 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE0LD_0LC0LC_1LF0LB_1RA0LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
