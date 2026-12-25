(* RRBA7_530.v — 11 machine-checked BB(7) RRBA proofs (shard 530) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_530_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LE1LD_1RD1RB_0LC0LF_0LA1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_1LE0LD_0RB0RF_1LG1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_02 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RD_1LE0RB_---1LF_1LB1LG_1RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LA_1RG0RE_1LA0RE_---1LG_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LE1RG_0LF0LE_0LA0RB_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LA0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LC0LD_0LE0RA_0LF1LG_1LG1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_08 : ~halts (TM_from_str "1RB0RB_0RC1LB_1LD1RE_1RE1LE_1RC0LF_---1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_09 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LE0LD_1LB1LA_1RF---_1RG1RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_530_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RE0LD_1RC1LF_0RG1RB_1RF0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
