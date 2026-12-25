(* RRBA7_1954.v — 30 machine-checked BB(7) RRBA proofs (shard 1954) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1954_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LF_1RE0RD_1LG0RB_0RE1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_01 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB0RE_---0RB_1LF1RG_1LA1RF_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_02 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LF_0RE1LE_1RF0RA_1LD0LG_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0RD_0LF0RB_0RD0LC_1LG1LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LF_1LE1LD_0LF0LC_0RB1RA_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_0RE1LB_0RB1RF_1LG1RE_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE1LF_1RF0RG_---1RE_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE1LF_1RF0RG_---1RG_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC0LA_1LE1RC_0RF1RE_0RC0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_1LE0RA_1RG0LF_0LE0RC_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_10 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_1LF0RC_1RB---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_11 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0RB0RE_1RG1LF_1LA0RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_12 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_1RG1LE_0RC0LB_1RD1RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_13 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_14 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE0LE_0RA1RB_---1RG_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_15 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LB0LD_0RB1RF_0RG0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE0LC_0LB---_0RA1RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1LC_1LF0LD_0LG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_18 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0RA_1LE0RA_0LF0LB_1RB---_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_19 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1LE_1LC---_1LF1RB_0LG0LD_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_20 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LG1LD_1LE0RF_0RA0LF_0LC1RB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_21 : ~halts (TM_from_str "1RB1RG_0LC0LG_---1LD_0LE0LD_1LF0LA_1LG1LB_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_22 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RC_1LB1LG_0RE1LF_1LD0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_23 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LG1LD_1RA0LE_---0LF_0RG1RF_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1LE1RA_1RC0LG_1LD1RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_25 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD---_0RD1RE_1LF1RG_1LF1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_26 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_1LE---_1LG1RF_1RB0RG_0LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_27 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC0LA_1LE1RC_1LF1LG_1RB0RF_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_28 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RG1LD_0LE1LA_1RF0LD_1RG---_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1954_29 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_1LC0LG_0LB1RB_0RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
