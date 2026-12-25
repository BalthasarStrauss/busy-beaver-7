(* RRBA7_967.v — 30 machine-checked BB(7) RRBA proofs (shard 967) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_967_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RB_0LA0LE_0LB0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_01 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD0RC_1RE0LA_1LB1RC_0LD0LF_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_03 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA0LD_0LE---_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RD0RB_1RG1RB_1LA0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_05 : ~halts (TM_from_str "1RB1LG_1RC1RE_0LD0LG_0RB0RE_1RF---_1LF0RA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE0LD_0RB1LF_0RB---_1RA0LG_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_07 : ~halts (TM_from_str "1RB---_0LC0LF_1RG0RD_0RE0LG_1LF1RE_1LD1LB_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_08 : ~halts (TM_from_str "1RB---_0LC1LC_1RA0RD_0RE0LG_1LF1RE_1LD0LC_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LF_1LE1RG_1LA1LC_1RD0LB_1RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_10 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RF_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_11 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0LD_1LA0RG_0RG0LF_0RF1LB_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_12 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_0LE0LG_1RF0RF_0RB0LB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LC1LD_1LE0RB_1RD0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_14 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LC0LE_0LG0RA_0RB1LC_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_15 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LD_1LE1LG_1LF0RB_1LC0RB_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_16 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_1LE0LA_1LF0RF_1RB0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_17 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA1RD_0RB0RC_1LF1RC_---1LG_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RG_0LF1LD_0RF1RG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LE1LA_0LF0LD_1RF1RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_20 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RD0RG_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RC_1LE1LB_0RF1LA_0RG1RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0RD_0RE1LE_1LD1LA_1RE1RF_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_23 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0LE_---1LE_1RF1LF_0RB0LC_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1RC_1LG0LE_1LF1LC_1RA0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_25 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_0LG1LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_26 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RA1LC_1LE1RD_1LF1LG_0RD---_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_27 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LB1RD_---1RE_1LB0RE_0LA1LG_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_28 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RB1RA_0LG0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_967_29 : ~halts (TM_from_str "1RB0RF_1LC---_0RF0LD_1RE1LE_1RA1LG_0LD0RE_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
