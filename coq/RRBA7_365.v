(* RRBA7_365.v — 11 machine-checked BB(7) RRBA proofs (shard 365) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_365_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RC0LD_1RA1LE_0RB0LF_0RF0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_01 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_0RC1RD_1LF0RA_1RD1LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_02 : ~halts (TM_from_str "1RB0RB_0RC1LB_0LD1RF_1LE1LG_---1RC_1RC0LE_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---1LG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE1LC_1LF0LD_0LG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_05 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RC_1LE1LF_1RC1LB_1LG0LA_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE1LB_1RG1LF_1LC0LA_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_0RG1LE_1RG0LF_1RE0LD_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RE_1RB0LC_0LA---_0RG0RD_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LB---_1LF1RG_0RE1LA_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_365_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1LD_1RA0LC_1RF0LF_0RE0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
