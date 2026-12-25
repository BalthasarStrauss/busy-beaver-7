(* RRBA7_413.v — 15 machine-checked BB(7) RRBA proofs (shard 413) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_413_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_0RD0RB_0LF0LC_1LG0LD_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_01 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1LC_1LB1RD_1LF0LB_0LG---_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_0LF0RE_0RB---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC1RA_---0LF_1RG0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RC_1LA0LG_0RA1LD_---1LB_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_05 : ~halts (TM_from_str "1RB0LF_1LC0LD_---1LD_1RE1LE_0RA1LF_0RG1RG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LA1RE_0LF0RC_1LG0LD_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_07 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LG1LD_0RE0LE_1LF1RE_---1LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_08 : ~halts (TM_from_str "1RB1LB_0LC1LE_---0RD_1LE1RD_1LF1LG_1RC0RC_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_09 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RD0RD_0RE---_1LF1RE_0RE1LA_0LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_---1RE_0LF1RB_1RF1LG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_11 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RB---_1RE0RE_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_12 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD1RG_0RF1LE_1RA0LD_1RF0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_13 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LE_1LC1RE_1RA0LF_0RA1LG_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_413_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE---_1LF0LB_0RG1LA_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
