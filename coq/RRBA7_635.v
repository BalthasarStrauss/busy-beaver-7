(* RRBA7_635.v — 12 machine-checked BB(7) RRBA proofs (shard 635) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_635_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_1RA0LA_1LB0LG_1LA0RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_0RE1LD_1LE---_1RA0LB_1LB0RG_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_0RB1LG_1LA0RE_0LC1RE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_03 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE1LC_1LE0LF_0LG1RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LF1LD_1RE0LE_0RE1LA_0LG1LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_06 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0LA1LG_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_07 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_1LF0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_1RC0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LC1LD_0LE1LE_1RA0LG_---1RE_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0RE1RC_---0LG_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_635_11 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---1RG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
