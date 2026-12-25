(* RRBA7_644.v — 17 machine-checked BB(7) RRBA proofs (shard 644) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_644_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0LE_1LE1RA_1LF0LC_0RG1LF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LE_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_02 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD1RC_1RA1LF_---0RB_0LA1LG_0LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_03 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1RE1LF_0RA---_1LB0LC_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RG1LE_0LD1LF_1LC0LD_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_05 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0RE1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_06 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_0RE0LE_1RA1LF_0RB1LD_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_07 : ~halts (TM_from_str "1RB0LB_1LC---_1LD1RD_1RG0LE_1LA0LF_0RD0RB_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1LE_0LA0LC_0RF0LF_1LG1RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_09 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD1LE_0LA0LC_0RF0LF_1LG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RC0LC_1RA0LG_0LG---_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_11 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0LB_0LG0LE_1LC0RF_1RA1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RF1RC_0LC---_1LG0LG_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RF0LD_0LE1LE_0LB0RE_1LD1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_14 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RF_1LE1RG_0RA1LF_1RC0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_15 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LA_0LE0LA_1RC0RF_1RG1RE_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_644_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE1RF_0RD1LA_---0RB_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
