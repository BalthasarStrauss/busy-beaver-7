(* RRBA7_2528.v — 30 machine-checked BB(7) RRBA proofs (shard 2528) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2528_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RE_0LE0LF_1LA0RD_0LC1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_01 : ~halts (TM_from_str "1RB1RD_0RC1LG_0RD---_1RE1LF_1LD1RF_0LG0LD_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RA0LE_0RE1LC_0LG1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_03 : ~halts (TM_from_str "1RB1RE_1LB0LC_0RD1RC_1RE1LF_1RA0RB_0LG1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_04 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD---_1LF1LA_1RD0RE_0RG0LD_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_05 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LE_1RA1LC_0LD0LC_---0RG_0RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_06 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE1LB_1RF0RG_0LD1RD_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_07 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_0RE0LE_1LF1RA_1RG0LC_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_08 : ~halts (TM_from_str "1RB---_0LC1LC_0LE0RD_1RE1RG_1LF0RA_1RD0LB_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_09 : ~halts (TM_from_str "1RB---_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_10 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0LB_1RG0LF_1LC0LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_11 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE1LC_1LB1LA_0LG1RC_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_12 : ~halts (TM_from_str "1RB---_1LC1RD_1RC0RB_1LE0RF_1LC0LE_0LD1RG_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_0LA0LC_1RF0RF_1LB0RB_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LC_1RA0RE_0LD1RF_1LB1RE_0LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_15 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LG_0RF0LE_1RA1LC_0LE0RA_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_16 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LG_0RF0LE_1RA1LC_1RG0RA_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_17 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_18 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_0LF1LC_0RB0LD_1LE0LG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_19 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1RA0LF_0RF1RA_0LB1LG_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LB_0RF0LC_---1RA_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_21 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RD_1LB0LB_0RA1RF_0RG0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RD_1LB0LB_0RA1RF_0RG1LC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_23 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LD0LB_1LE0RG_0LF0RB_1RA1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_24 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_0LF1RA_---1LG_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_25 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA0LD_1RE---_1LE0LF_0RF0RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_26 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE1LD_0RE0RF_1RG1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_27 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LB_1RG0RE_1LA1RF_1RA0LE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_28 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1RF0LB_1RA0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2528_29 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LE_1RE0RF_1LB1LC_---1RG_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
