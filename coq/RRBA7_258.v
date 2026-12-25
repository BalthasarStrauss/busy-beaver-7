(* RRBA7_258.v — 14 machine-checked BB(7) RRBA proofs (shard 258) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_258_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RE0LF_1RA1RF_1RA0LG_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LD1LF_1RF1RE_0LF0RG_---1LG_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_02 : ~halts (TM_from_str "1RB0LG_0LC1LD_0RC1RD_1LE1RF_0RB1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_03 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD1LA_0RF0RE_1LB1RD_1LE1RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_04 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LF_0LA0LC_0RC1LC_0RG0LG_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_0LB1LA_1RD---_1RG0RG_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE1RD_0RE---_1LA0LG_0RB0RC_0LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_07 : ~halts (TM_from_str "1RB1LB_0RC1RD_0LD0RA_1LE---_1LF0LE_0LG0LG_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG0LD_1LA0RD_0RF---_0RB1LA_0LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0RF_0LE0RB_1LA1LF_1RD0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1LF_1LA0RE_---1RF_0LC0RD_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_11 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1RD_1RE0LF_1LC1RC_---0LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_12 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF1LF_1LC0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_258_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0RD_1LF0RE_0LB1RD_1LG1LD_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
