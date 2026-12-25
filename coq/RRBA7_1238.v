(* RRBA7_1238.v — 30 machine-checked BB(7) RRBA proofs (shard 1238) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1238_00 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LB_0LE1LF_1RF1RA_1RA1LG_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_01 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_1RE0RE_0RE1LA_---0LG_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF1LD_1LE0LC_0RB1LG_1RA0RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_03 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1LC_1LE1RB_1LA0LE_0LD0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_04 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1RG_0RB1LF_1LD0LD_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LC_0RE1LA_0RB1RD_1RA1RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA1LD_1LE---_0LF0RB_0RB0LD_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_07 : ~halts (TM_from_str "1RB0LC_1LB1RA_---1LD_1LE0LG_1RF0LE_1LC0RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LE_1LE0LB_1RA0LF_0RF1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA0LG_1LD0LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_10 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE0LD_0RA0LF_1RA0LB_---1LG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_0RA1RC_1RA0LG_0RG---_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_12 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RA1LD_0RE1LE_1RA0LF_1RC0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LD_1LE1LE_1RF0LC_1RC1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_14 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LB_1RE0RC_1LC0LF_0LE0LG_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_15 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RB_1LD0LE_0LG0LF_1RA1LE_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_16 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA1RA_0RF1LB_0LC1LD_0RC1RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_17 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0LG_1LC1RE_0RF---_1LD0RF_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_18 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LE_0LC---_1LF1LE_0RB1LA_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_20 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE---_0LF1LC_0RB1LA_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_0LE0RF_1RF1LD_0RA0RF_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_0RA1LF_1LG---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_23 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RA_1LE1RC_---1LF_1LG1LD_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LE_1RF0LB_1LD---_0LG0RF_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_25 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD1LF_0RF1LE_---0LA_0LF0RG_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_26 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_1RF0RB_---0LC_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_27 : ~halts (TM_from_str "1RB1RA_1LC---_0LF1LD_1RA0LE_1RG0RB_0RE0LD_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_28 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LB1RD_---1RC_1LF0RF_0RA1RG_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1238_29 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RA1LD_0RE1LE_1RA0LF_1RC0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
