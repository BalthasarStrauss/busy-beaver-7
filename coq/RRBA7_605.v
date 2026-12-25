(* RRBA7_605.v — 18 machine-checked BB(7) RRBA proofs (shard 605) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_605_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG0RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA1LD_1RA0LE_---0LF_0LB1LA_1RD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_0RF0LE_0LD1LD_1RA1RF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_03 : ~halts (TM_from_str "1RB1LB_1LC0LE_0RG1LD_1LA0LC_---0LF_1RC0LD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LE0RC_1LC1LF_0LG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LG0LF_1RE1RC_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB1RD_0LB1RF_0RA0RG_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RG0LE_1LD0LF_1RA0LD_0RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1LC_1LE1LF_1RD---_0RB1LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1RB_1LE1LD_0RF1LA_0LG0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LB_1RE1LC_1RF1RE_---0RG_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_11 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC0RA_1LF0LG_1RF0RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_12 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_13 : ~halts (TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_1LA1LG_1LD0RB_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0LB_---0LA_0RF1LC_0RG1RG_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_15 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_1LG1LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_16 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RA_0RE0RG_1LF1LA_1RE0RC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_605_17 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD1RE_0RC1LG_---0RF_1RB1RG_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
