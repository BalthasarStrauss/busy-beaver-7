(* RRBA7_2547.v — 30 machine-checked BB(7) RRBA proofs (shard 2547) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2547_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1LE1RD_0RB1RE_1RE1LG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0RC0LE_0LD0LE_0RG---_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_02 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD0RG_0LE1LE_1LA1LD_---1RA_0LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0RD0RA_1RB0RF_---1RG_0LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1LE0RA_1RF1LC_0RB0RD_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_05 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RE_1LC1RG_0RA1LF_1RE0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_1LE0LD_1LA1LF_0LD---_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LC_1RD0RB_0LA0RF_0RG0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_08 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RC_1LD1LE_0LF0LE_0RG0RF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_0RB0LD_1LF0RG_1RA0LA_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LB0LG_1RC1RB_0RA1RE_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_11 : ~halts (TM_from_str "1RB---_1RC0LA_0RD1RF_1LE0RB_1LF1LD_0LG0RC_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_12 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LA_1LE0RB_1LF1LD_1RE1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LE1LA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE1RC_1LA1LG_---1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_15 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RG_1LE0RC_1LF0LE_1RC0RG_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_16 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_17 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LD1LB_1LE---_0RF1RE_1RA0RE_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_18 : ~halts (TM_from_str "1RB---_0LC1LG_0RC1RD_1RE0RC_1RF1RA_0RG0LG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_19 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LC_1RA0RE_0LD1RF_1LB1RE_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LB_0RA---_0RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_21 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LD0LC_1LE0RE_1RF0RA_0LE1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_22 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RF1LD_0LE1LA_1RC0LD_1RG0RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_23 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RF0RB_1RB0LE_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1LA_1LE1RD_---1LC_1RA0RB_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_25 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RF_1RE---_1LA0LE_1LE0RG_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_26 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1RA_1RC1LE_0LF1LD_1LB1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_27 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_0LE0RA_0RF0RG_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC2 mir=False *)
Lemma rrba_2547_28 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RD0LC_0RE0RE_0RF1RB_1RF0LG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2547_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RB1RE_0LF0RC_0LA1LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
