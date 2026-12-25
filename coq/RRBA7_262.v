(* RRBA7_262.v — 16 machine-checked BB(7) RRBA proofs (shard 262) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_262_00 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RD0LB_0RA0RD_1RD1LF_0LG0RC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_01 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_---1LC_1LA1RE_1RA0RB_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RE---_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF1LD_1LA---_0RG0LA_0LC0RG_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_04 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RG_1RE1LB_1RF0LA_0LB0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_05 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD1LB_0RA0LG_0RD0LF_1RD0LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0RD_0RB1LB_1RG0LF_0LC1LF_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_07 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RC1RD_1LE1RG_1LA0LB_---0LD_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LC1RD_0RF0LB_0LA1LD_0RC0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RD_1LE0RA_0LA0LF_0LD0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_10 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LD1RC_0LG1LE_0RB1LF_0RA0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_1LE1RC_1LF0RF_1RB0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RF1LD_1RE0LC_1RF1RD_1RA1RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RA1LD_0RE1LB_---0RF_1RE1RC_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1RD0LA_0LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_262_15 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG1LD_1RB1LF_0LC1RA_0RB---_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
