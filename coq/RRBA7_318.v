(* RRBA7_318.v — 18 machine-checked BB(7) RRBA proofs (shard 318) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_318_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_0LG0LE_1LA0RE_0LC0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_01 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_0RC0RF_1LD0LE_1LA1RG_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_02 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RC_1RA0LE_1RB1LF_1LB0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RA_0RB0LE_0LF1LA_1LD0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_04 : ~halts (TM_from_str "1RB1RE_0LC1RF_1LA0LD_1LE1LC_0RF1RC_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA1LD_1RE0LC_1RF1RD_0RA1RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RE1LE_1LD0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD0RA_1LE1LA_0RF0LE_1RG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LF_1LB0RC_0RG1LD_0LC0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_09 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE0LG_0RA---_1RG0RG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD1LE_1LB0RC_0LC0LF_0LA1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RA0LE_0RF1LD_1RG0LF_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_12 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LG1LD_1RD0RA_0LF0RD_1LD1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LA_1LC0LE_0RA0RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD1LE_1LC1RD_1LC1LB_0LA1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_15 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LC0LD_0RE1LD_1LF1LA_1LG---_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_16 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD---_1RE1LE_1LD1RA_1RC0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_318_17 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RE_1LE0LG_1RB1LD_0RB0LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
