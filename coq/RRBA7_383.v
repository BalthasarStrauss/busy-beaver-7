(* RRBA7_383.v — 21 machine-checked BB(7) RRBA proofs (shard 383) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_383_00 : ~halts (TM_from_str "1RB1LG_1LC---_1RA1RD_1LF0RE_0LD1RC_1LG0LF_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_1LG1RE_1LC1RE_0RB0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_02 : ~halts (TM_from_str "1RB0LG_1LC0LA_---0LD_0RE0LB_1RF0RA_1LB1RE_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LD_0LB0RE_1RD1LF_0LE0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_04 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_1RC1RD_0RD1LB_1LC0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_05 : ~halts (TM_from_str "1RB0LG_1LC0LC_1LF0LD_0RE0RG_1LB0RA_1RE1LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_06 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RE1LE_0RF0LA_1RB1RA_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LB_1RA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_08 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LE1LD_1RE1RA_1LB1RD_---1RG_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_09 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LD1LC_1RB1LE_0RA0LB_0RD1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LC0LD_1LE1LF_1RD1LA_1LD0RG_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0RD_1RF1LE_0LF0RG_0LB0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_13 : ~halts (TM_from_str "1RB0LC_0LC1RA_---1LD_1LE0LG_1RF0LE_1LC0RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_14 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LG1LD_0RE1LA_0RF1RE_1RC1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA1RF_0LG1LE_0RC0LB_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_16 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_1RF0RB_1LG---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_17 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RG_1LF0LE_---1LA_1RB0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_18 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1RE1LF_1RA1LA_---0RG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_1LE0RF_1RD1LG_0RB0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_383_20 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LG1LD_0RA---_1LF0RB_1LC1LE_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
