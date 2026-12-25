(* RRBA7_938.v — 30 machine-checked BB(7) RRBA proofs (shard 938) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_938_00 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RB_1LE0LA_1LA0RF_---1LD_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_01 : ~halts (TM_from_str "1RB1LD_0LC---_0RC1RD_1LE1RF_0RA1LF_1LG0RD_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_02 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RD_1LB1RA_1RG0LF_0RB1LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LF_0RA0LA_1RB0LG_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_0RA0LE_0LF1LB_0RF1RG_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LG1LD_1LE1LA_1RC0RF_1LC1RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_06 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RG_1LB0RF_1LA1RD_1RB0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_07 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD1RC_1LA1LE_1LG0LF_0RF0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_08 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LC0LD_1LA1LE_1RA1LB_1RB1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_09 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_1LE1LA_0RC0LF_0RF1LG_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_10 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RG_1LE1LB_---1LF_0LG0LA_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF0LD_1LA0LB_0RC---_1LD0RG_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_1LD0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD1LD_1LA0LG_0RA0RF_1LF1RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RC1LD_---1LE_0RG1LA_1LC1RB_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LG_1RE---_1RF0RE_1LA1RA_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_16 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RE_1LE1LB_1RA1RG_1LC0RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_17 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RF1LC_0LB0LA_---0RG_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_18 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RF_1RE1RG_0LA0LF_1LC0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_19 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LG_0LF0LD_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_20 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RB1LD_1LE0LF_1RA---_1LF0LG_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1LG1LC_1LF0LF_0RB0LD_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_22 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_1RA1RG_1LF0RD_0RC1LG_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0LF_0RF1RD_1LB0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_24 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LD---_1LE1LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_25 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF0LD_1RD0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_26 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_1LA0RA_1LD0LG_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_27 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1LE1LF_1LA1LE_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_28 : ~halts (TM_from_str "1RB1LD_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_938_29 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RG_1LE1LE_0RB1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
