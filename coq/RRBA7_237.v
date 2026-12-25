(* RRBA7_237.v — 18 machine-checked BB(7) RRBA proofs (shard 237) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_237_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_0LE0LF_---1RF_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1RE---_0RB0LC_1RG1RD_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_02 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1LF_1RA1LE_0LF0RB_0RD0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_03 : ~halts (TM_from_str "1RB0LB_1LC1RC_1RE0LD_0RC0LG_1RA1LF_0RC0LC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_04 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RA0RD_1RE0LF_1LD0RC_1LG0RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RG_0LD1LB_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_06 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RC1LF_0LD0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_07 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LA_0LC0RE_0RA1LF_0LG---_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LD_1LE0LG_0LF1LA_0RA---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RF0RG_0RA1RD_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_10 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LE_1RE1RA_1LF1LD_1LG0RC_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_0RE1LA_0RA1RG_0LC0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_12 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD---_0LF0RA_1LF0LD_0LA0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD1LE_1RA0LE_0RF1LD_1RF0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_15 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RF1RC_0LB---_1LG0LG_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_16 : ~halts (TM_from_str "1RB1RC_0LC---_1LA1LD_0RE1LG_1RE0RF_1RA1RG_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_237_17 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD1LB_1LE0RA_1LF1LC_1RD---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
