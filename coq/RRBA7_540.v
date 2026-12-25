(* RRBA7_540.v — 17 machine-checked BB(7) RRBA proofs (shard 540) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_540_00 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD0RE_0RE---_1LF1RE_1LD1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_01 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1RA_1LE1LG_0LF1LA_1RC---_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LF_0RE0RD_1LE1RC_---1LA_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0RE0LA_0LF0RG_0RA---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_1LF1RE_0LA1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RB_0LG1LA_0RB---_0LC1LF_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_07 : ~halts (TM_from_str "1RB---_1LB0RC_1LD1RC_0RF1LE_1LF0LD_1LA1LG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LG---_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_---1LB_1RA1RG_1LC1LB_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_10 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RF1LD_0RE0RB_1LA0LE_0RG1RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB0RC_1RF1RF_0LB1RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_12 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1LG_1RE0LC_1RF0RD_1LB0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LD_1LE0LC_1RF1LF_0LD0RB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_0LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_15 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1RG_1LE1RC_0RA0LB_1RC0LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_540_16 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RF1LD_1LA1LE_0LF0LC_0RB0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
