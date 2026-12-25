(* RRBA7_1647.v — 30 machine-checked BB(7) RRBA proofs (shard 1647) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1647_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LA_1RE---_0RB1LE_1RG0LE_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_0RB---_0LF1RG_1RC1LE_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_02 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD0RE_0LA1LF_1RC1RD_1LB0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_0RE0RA_1LA1LC_0LC---_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_0RC0LG_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_05 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LD1LE_0RB0RD_1RD0LF_1LG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_---1LD_0LE0LA_1RA0RF_0RG0LD_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0RC_1LC1LA_1LG0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_0RF0RG_1RE1LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_09 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0LE_---1LE_1RF1LF_1LG0LC_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_10 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LG_1LE0LD_0RA0LC_0RG0RA_1LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_11 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RC0RD_1LB0RE_1RF1RA_1RD---_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_12 : ~halts (TM_from_str "1RB1RD_0LC0RG_---1LD_1RA0LE_0RF1RB_1RF0RA_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1LB_1LA1LG_---1RF_0RA1RC_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_0RB1LG_1LC0RF_0LB1LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_15 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0RB0LG_0LE0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_0LE---_0RC1LB_0LF1LE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_17 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RC0LE_0RD0LD_1RB---_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_18 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LA1LD_1LE0RB_1RD0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_19 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RF_1LA0RC_0LA1LB_0RG---_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_20 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RC_---0RE_0RG1RC_1LC1LG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_21 : ~halts (TM_from_str "1RB1LG_0LC0LE_0LD1LC_1RD0RA_0RA1LF_1LG---_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_22 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0LE_1LC1RG_1LF1LC_1RA0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_23 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD1LG_1RE---_1LB0RA_1LC1RF_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_24 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_0RE0RA_1LA0LA_0RG0LC_0RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_25 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_1LG0RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_26 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_27 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RE0LD_1LB1LF_1RF1RB_0RA1LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_28 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LF0LD_0RD1LA_1RD0LC_0LG0RF_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1647_29 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_0LF0LD_1RC0RE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
