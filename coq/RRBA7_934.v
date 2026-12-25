(* RRBA7_934.v — 17 machine-checked BB(7) RRBA proofs (shard 934) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_934_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD0RB_1LA1RC_1RE1LF_1LG0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_01 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LD_1RA0LE_0RA0RB_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_02 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1RF1LD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RD_1RA0LE_0RA1LD_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0RC1RE_0LF1RB_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LA_1LA1RE_0LF1RB_---1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_07 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RG_1RA0LE_0RA1LF_1RF0LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_08 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0LE_0RE1RB_0RB1LF_---1LG_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_09 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RG_0LE0RA_0LC1RF_1RE---_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1RE_1RF1LE_1LG1RF_---0RB_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE1RD_1LG0RC_0LF0LB_1LA0LC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_12 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LA0LE_0RF1LB_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_13 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RC1RE_0LG1RF_1LB0RE_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_14 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RB_1LE1RA_1RG0LF_0LG1LE_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_15 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD0LG_0RA1LE_1RF0LD_1RA1RE_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_934_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RA1RD_1LE1LE_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
