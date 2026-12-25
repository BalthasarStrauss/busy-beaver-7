(* RRBA7_426.v — 18 machine-checked BB(7) RRBA proofs (shard 426) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_426_00 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1LF_0RA1LE_1RG0LC_0LB0RD_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0RE_1LF1LE_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0LG_1LE1RG_1LA1RA_---1LC_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LE0RD_0LF1RC_0LA1LC_1LF0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LB0RC_1RA0RE_1LC0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE1LG_0LB1LE_1RB0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_06 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_0LE0RF_0LF0LG_1RA---_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LD_0RE1LA_1LA1RA_---0LG_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE1LD_0RA0LF_1LF1RA_0LA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_09 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LE1RC_0LG0LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_10 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1LF_1LB1LE_0RG0LC_0LB0RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LF0RD_1RE0RD_0RC0LA_1LA1LD_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RD0RF_1LC---_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1RE0LG_1LC0LA_1RA0RE_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1RD_0LG0LE_0RF0RB_1LD0LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RF_0RE1LA_1RE0RB_0LF1RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RC_0RC1LE_0LG0LF_1LA0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_426_17 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1LF_0LE0RA_1RA0LD_1LC---_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
