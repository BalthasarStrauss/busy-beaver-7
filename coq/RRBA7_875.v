(* RRBA7_875.v — 30 machine-checked BB(7) RRBA proofs (shard 875) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_875_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1RG1RE_0LF0RC_0RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_01 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_1LG1RE_1LB0RF_0LD0LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_02 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LE_1LB0RF_1LD1LC_1RB1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_03 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RF_1LE0LD_0RC0LA_0LE1RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_04 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LD1LB_1LE1RG_1LF0RF_1LA0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_05 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0RE_1LC1LB_1RC0RF_1RG1LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_06 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LE1RD_0RB0RC_1RA0LF_0LE1RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_0RE0LC_0RA0RF_---0RG_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_08 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD1LC_---0RB_1LF0RE_1LG1LA_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_1LA1LF_1LD1RF_0LA0RC_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_10 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RC_1LF0RA_1LA---_1LG0LB_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LD1RD_1RE0LA_1RC1LG_0LE1LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LG0LD_1RE0RA_0RA---_0LD1LE_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC1RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_14 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RD1LD_0LE0RF_1LC1LA_1RG0LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_15 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_1RG0LE_1LB1RF_1LC---_0RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_16 : ~halts (TM_from_str "1RB1LG_0RC1LB_1RD0LB_0RE1RC_1LE0LF_1LB0LA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_17 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LE1LD_1LC0RF_0RA0LC_1RC1RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_18 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LE1LD_1RE1LF_0RG0RD_1LA0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_19 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_0LE0LG_1LF---_1RF0RG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_20 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1LA---_1LF1LC_0LC0LG_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_21 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LE0LC_0RF1LG_1LG---_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_22 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1LD_1LB0LE_0LF0RC_0RF1RG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_23 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RC_1LE1LA_1LF0LE_0LA0LG_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_24 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RC1LA_1LE0RA_---0LF_1LG1RG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_25 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF1RB_1RG---_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_26 : ~halts (TM_from_str "1RB1RE_1LC1RF_---1LD_0LE0LG_1RA0LF_0RA1LF_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_27 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RD_0RE1LA_0RF0LF_0LA1LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_28 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD---_0LE1LA_1LF0RD_0LG0LF_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_875_29 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RB1LD_1RE0RA_---0RA_0LG0RE_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
