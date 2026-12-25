(* RRBA7_694.v — 26 machine-checked BB(7) RRBA proofs (shard 694) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_694_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1RD1LE_0LF0LC_0RB---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LA0RD_1LE1RD_1LC1LF_0LA0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LG0LE_1LA1LF_1RC0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0RC1LE_0LF0RD_0RB0LG_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_04 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB1LG_0LC0LF_1RG0RD_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RE_---1LB_1RA1RG_1LC0RG_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LC1RD_1LE0RB_1LF0LE_1LB1LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_08 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_1LG1LF_0LA1LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_09 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_0LE1LG_---0RF_1LG1LB_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_10 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_11 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LB1LF_1LA0RA_1LC0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_13 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LB_1LE0RA_1LF0RG_0RD0LC_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_14 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LG_0LF0RA_1LB0RA_0LA1RC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_15 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_1LE1LB_1LB---_0LG0RD_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LE0RF_0LF0LB_1RA---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_17 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RB_1LG0LE_1LB1LF_1LE0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0RE1LA_1RF0LA_1LA0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_0LD1RG_1RE0LA_1RF0RF_1LB1RD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_20 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1LE1LB_0LA0LG_---1RE_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_21 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RA0RE_0LF0LA_1LC---_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_22 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0RE_0LE---_1LG1LF_1RG0LE_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_23 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE0LF_1LC1RG_1LA1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_24 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LF_1RE0LF_1RB1RC_0RA1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_694_25 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LF_1LC1RF_0LD0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
