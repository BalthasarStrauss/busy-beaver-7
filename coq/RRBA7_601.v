(* RRBA7_601.v — 19 machine-checked BB(7) RRBA proofs (shard 601) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_601_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_1LE1RF_0LG0RD_1LB0RA_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0RC_0RF0LC_0RB1RG_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_02 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RG0LD_0RE1LF_1RD0LC_0LB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_1LE1LC_1LF0LB_0RB---_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_04 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RD_0LA1RF_0LB1LA_0LG0RF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_0LF0RC_0RB---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RG1LD_1RE0LC_1RA1RE_---1LB_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0LD_1LE0LF_1RF---_0LG1LD_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RE0LE_0RA1LB_0LA0RD_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0RA_1LE1LG_1RF1RE_1LD1RF_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_10 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LA0RD_1RD0RE_1LB1RE_0LD0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LF0LE_0LD0RB_0RA1LG_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_12 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD0RD_0RE1LA_1LA1RE_1LG1LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_13 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1LE_1LF0LG_1RF0RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RF_1LA0LE_1RA0LF_0RG1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_15 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LA_1RE0LF_1LD0RF_0LG0RB_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_16 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LD_1RA0LE_0RF1RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA1LE_0RF1LA_1RF0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_601_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RD_1LE0LE_0RF1LA_1RG0LD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
