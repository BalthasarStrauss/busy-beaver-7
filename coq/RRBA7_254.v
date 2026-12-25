(* RRBA7_254.v — 19 machine-checked BB(7) RRBA proofs (shard 254) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_254_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RB0LD_1LE1LC_1RF0RC_1RB1RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_01 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE0LB_1LB1LE_0RG0RD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0RE_1RE1RA_1LF1RC_1LB0LF_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_03 : ~halts (TM_from_str "1RB1RD_0LC---_0RC1RD_1LE1RF_0LA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RC_1LF1LB_1RF0LA_0LD0LG_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LD_1LB0RE_1RD0RA_---1RE_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1RB_0LE1LE_1RE0RA_1RG---_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_07 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_0RF1LC_0LB0LA_---1RG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1LF_1LE0LA_---1LA_0RG0LF_1RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_09 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1RA1LB_1RA0LB_1LG0RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_10 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RA_0RE0RG_1RF---_1LA0LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1RB0LG_1RG0RF_0LC---_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_12 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RC---_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RA1LE_1RD0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LC0LD_0LE0RA_0LF0RE_1LG1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_1RG0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_16 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RA---_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_17 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LC0LD_0LE0LF_1RF0RE_1RA1RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_254_18 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LC_0LE1RG_1LB1LA_---0RG_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
