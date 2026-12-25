(* RRBA7_599.v — 23 machine-checked BB(7) RRBA proofs (shard 599) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_599_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0LA_1LE0LD_0RA1LG_1RA1LF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_01 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD1RD_1LE0RB_0RA1LF_0LA---_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RA0LD_0LE0LG_0RC0LA_1RA0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD1RF_1RC0LE_0LG1LC_1LE0RC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RC_0RC1LE_0LG0LF_1LA0LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_1LE0RA_0LG0LF_1RC0RE_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE0RA_0LB0LG_0RA---_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0RE0LF_---0RB_1RA0LG_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_09 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_1LE1RF_1LF0RF_1RB0LD_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_10 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RF_---1LE_0LA1LB_0RA1RA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0LF_0LE1RE_1LA---_1LC0RA_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1LD1RE_0LF1RB_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LE_1LF0LD_1LA0LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_14 : ~halts (TM_from_str "1RB0LB_0LC0RD_---1LD_1LE1RF_1RD1LF_0RA1LG_0RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_15 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RC_1RE1RD_1RF0LD_1LG0LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_16 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0LA_1LC---_1LA0RB_0LD1RG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_17 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD1RA_0LE0RF_1LF1LB_0LG0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_18 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA0LG_1RA1RE_0LB0RA_---1RC_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_0LF1RF_1RG0RE_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_20 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RC1LB_1LG1LF_0LA1LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1LC1RF_---0RA_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_599_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_---0RB_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
