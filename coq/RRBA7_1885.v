(* RRBA7_1885.v — 30 machine-checked BB(7) RRBA proofs (shard 1885) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1885_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA1LC_---0RE_1RG0RF_1RE0LB_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LE_1RB1LG_0LC1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_---1LD_1LE1LG_1RB0RB_1RG1RF_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_1LB1RD_1LC0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_04 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LF1LD_1LE1LG_1LC1RE_1LA1RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_05 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA1LG_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_06 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0LA1LF_0LG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_07 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1LC_1LE0RD_1RF0LA_0LG1RD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_08 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RF_0LF1LC_0LA0RG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_09 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_0RB1LE_0LF0LA_0LD1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_0RB0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA1RA_0LC0RF_0RD0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_13 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LF_1RE0RA_1LG0LB_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1LG_1LC1LF_1LD1RF_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_15 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RA_1LB0LB_0LF0RB_0RG0LE_1RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_16 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0RB0LF_0RD0RF_0LC0LG_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0LB1LE_0LD0LF_1RA1LA_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_18 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_1LE1LG_0RA---_1RE0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_19 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0LE1RE_0LF1LB_0RF1RG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LE---_1LF1RE_1LA1LG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_21 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RF_1LG0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD---_1LE1LA_0RF0LE_1RG1LF_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RB1LA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_24 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0RD_1LE1RC_0LF0RG_0RF1RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_25 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0RG_1LE1RB_0LA0LE_0RB1LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_26 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_1LG0LE_1LA0RE_0LC0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_27 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_28 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RB0RE_0RF1RF_0RA0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1885_29 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RD_1RA1RE_1RD1LF_---0LG_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
