(* RRBA7_841.v — 30 machine-checked BB(7) RRBA proofs (shard 841) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_841_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_0RE1LA_0LC1LF_1LG0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD---_0LE0LA_1LA0RE_1RG1LG_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_02 : ~halts (TM_from_str "1RB1RA_0RC0RF_0LD0LE_1LE0LA_0RA1LD_1RG1LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_03 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RG0LD_1LE0LC_0RF1LG_---0RB_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_04 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LG1LD_1LE1LF_1LA0RE_1RE---_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0RE0LB_1LF0LE_0RB0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_---0LD_0RE1LG_0RF0LE_1RA1RF_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_07 : ~halts (TM_from_str "1RB0RD_0RC1LF_0LD0RA_1LE0LC_1RC0LB_1LB0RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_09 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RF_1LE0LG_---1RA_1RD0LD_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_1LG0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LF0LD_0RE1LG_0RF0RA_1LD1RF_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_12 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_0RE0LB_1RF---_0RG0LD_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LE0LA_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_14 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD0RD_0RE1RD_1LE0LF_0LA1LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_15 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LC0LB_1RE---_0RF0RG_1LF1LD_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_16 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0RD_0RE1LE_0LB0RA_1RB0RC_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_17 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RG0LE_1LC1RF_1RD0LG_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_18 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_0LE1LG_0RF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1RC0LG_0LF1RB_1LA---_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_20 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_21 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1LE1LB_1RA1RG_1LC0RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_22 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE1LD_1LE0RD_0RF1LB_0RA1RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_23 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1RA_1LE0LE_1LA0LF_1LG---_0RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_24 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1LF_1LE1RD_0LA1LB_1LC0LG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_25 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1LD_1LE0LB_0LF0LG_1LA---_0RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_26 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RE0LD_0RB1LE_0RF0LF_1RA0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_27 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0LF_0LA0RD_1LG1LF_---0LA_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_28 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_0LA1LA_1RC0LC_0RG1LC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_841_29 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RA_1RC1RG_0LG1RF_1LC0RF_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
