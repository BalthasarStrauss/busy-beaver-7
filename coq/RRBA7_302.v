(* RRBA7_302.v — 12 machine-checked BB(7) RRBA proofs (shard 302) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_302_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LC0LE_1LF1LD_0RG---_0RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_0RF0LC_1RA0LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_---0LD_1LE0LF_1RC0LA_0RG0LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_0LG0RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RG0LD_0RE0LC_1RA0LF_1RE0LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_05 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LE_1LC0RC_1LA---_0RA0LG_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_06 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RE0LD_0LC1LF_0RA1RB_0LG1LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0LE_---1LE_1RG1LF_0RA1RA_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_1LB0LF_1LF1RE_1RC1LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_0RC1LE_1RF0LD_0RG1RE_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_10 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LC0LD_0LF1RA_0RB0LA_---0LC_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_302_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0LE_1LE0LA_0RG0LF_1LA1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
