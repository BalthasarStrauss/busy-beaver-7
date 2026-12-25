(* RRBA7_1242.v — 30 machine-checked BB(7) RRBA proofs (shard 1242) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1242_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RE_1LA0LE_0LG0LF_---0RA_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1RC0LA_1LG0LF_---0LD_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RE1RD_0RE0RB_1LG0LF_0LG---_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_03 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE0RE_0RF1LB_1LE1RF_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LB1LE_1LG0LF_0RA0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1LE_1LC1RB_0RD0RF_0LF0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_0RD0RF_1LE1RA_0LD1LA_0RB0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_07 : ~halts (TM_from_str "1RB1RC_0RC1LG_0RD1LE_1LC1RD_0LF0LB_0LA---_1RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RA1LD_1LE0LC_0LB0RG_1RE---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_10 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0RC0LA_1LF1RE_0LG1LB_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_11 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE1LG_0LC1RF_0LA0RG_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_12 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0RC_1RE1LF_0RB---_1LG1LB_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_13 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RE0LE_0RF0LD_1RB0LG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RG0RD_0RE1LA_1LD1RE_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_15 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RD0LB_1LG1RE_1RB---_1RG1LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_16 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RC_1LA1RA_1LF1LG_---1RB_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_17 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LA_0LC1LE_1RF0RG_---0RG_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_0RE1RG_1RA0LC_0LE1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_19 : ~halts (TM_from_str "1RB0LG_0LC0RF_---0RD_0RE1LE_1LD1LA_1RE1RF_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0RE1LA_1RF---_1RC1RE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_21 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_0LE1LF_---0RA_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_22 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_0LG1LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_23 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RA---_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_24 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LE0LD_0LE---_0LF0RA_0RF1LG_1RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_25 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0RB_1LB0RC_1LF0LA_0LG1RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_26 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD---_1LE0LG_0RB1LF_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_27 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA---_1LD1LE_0LF0LG_0RA1LF_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_28 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_1RE0RF_1LC0RF_0LC1RA_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1242_29 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1RE1LF_1LA0RC_1LG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
