(* RRBA7_3548.v — 25 machine-checked BB(7) RRBA proofs (shard 3548) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3548_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE---_0LE0LF_0LG1RA_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB0RC_0LD1RF_0LB1RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_0LB0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LC1LD_1LE0LD_0RF0RC_0LD1RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB0RF_1RG0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LD1RE_0RC1LA_1RG---_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_06 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LC0LD_1LE1LG_0LF1LA_1RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_07 : ~halts (TM_from_str "1RB1LB_1RC1RE_0LD1RC_1LA1LD_1LF0RB_---0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_08 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LD1LC_0LE1LB_1RA0RG_---1RG_0RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_09 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0RF_0LA1LA_1RC0LC_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_10 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD1LC_1RE1RD_---0LF_1LB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_11 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RD_1RB0LE_0LA0LF_0RD0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_12 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_1RC0LG_1LC0RF_0LB1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_14 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LG_1LE0RA_0RB0LE_1RA0LG_1RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_15 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LD_1LF0RE_1RG0RC_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD1LG_0RE1LA_1RF---_1LC0RB_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_17 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RE_0RE---_1RF0LG_1RC0RC_1LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_18 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LE1LD_1RA0LC_1LF1RF_0RE0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_19 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RC_1RA1RE_0RG1LA_0RD0LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_20 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB1LG_1RG1RF_1LG0RE_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_21 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1LF_1LB0RA_1LC1LG_1LG---_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_22 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB0LE_1LE0RB_1LF1LD_0LG1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_23 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LF_0RA1LE_1RF0LD_1RA1RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3548_24 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RD_1RA1RE_1RD0RF_1LA---_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
