(* RRBA7_2557.v — 30 machine-checked BB(7) RRBA proofs (shard 2557) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2557_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD0LB_1RE1RC_1LB0RA_0RD0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LF1RE_1RF0LD_1RA1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_1RF1RE_1LC1RC_0RA1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_1RF0LE_1LF0LC_1LC0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE0RG_1LF0RB_1LA1LD_0LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_05 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1LD_1RE0LC_1RF1RD_0LF1RG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_06 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RE1LE_1LF0RG_1LG1LD_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_07 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RG_1RE1LF_1LD0LC_0LE0LA_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_08 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LF_1RE0RA_1LB1RC_1RC0LG_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LC1RG_0RA1LF_0LG0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_10 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE1LE_1RG0LF_1LC0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_11 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LF_1RE0RE_0RB1RA_0LD1LG_1RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_12 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_0LE1LF_0RC1LA_1LD0RG_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1LA1LB_1LE1RF_0LG0RB_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_14 : ~halts (TM_from_str "1RB---_1LC1RF_---0LD_1LE1LF_0RB1LA_1LD0RG_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_15 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE1LF_1RD1LA_1LD0RG_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_16 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RA_1RE0LF_1LF0LC_1RB0LG_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RD_0RA1LE_1RF0LD_0RG1RE_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_18 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_19 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_1RE0LG_0LF0RB_0LA0LG_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1RE0RA_1LA1RC_1RC0LG_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_21 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1RE_1LB0RF_1RC0LB_1RG1RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_22 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LA_1RE0RE_1RF1RD_1RA0LC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1RF0LA_1RA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_24 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE---_1LE0RB_1LG1RA_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_25 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RG_1RA1LE_1LF0LD_0RB0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_26 : ~halts (TM_from_str "1RB0LD_0RC0RE_0RD0RA_1LE1RG_0LF0RC_1LC1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_27 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_1RF0LB_---0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_28 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2557_29 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_0RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
