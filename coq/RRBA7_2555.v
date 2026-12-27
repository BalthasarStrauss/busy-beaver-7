(* RRBA7_2555.v — 30 machine-checked BB(7) RRBA proofs (shard 2555) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2555_00 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RD_0LF1RE_1LA0RD_0LG0LB_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RD_1LE0LG_0RF0LB_0RB1RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_02 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RG_1LE1RB_0RF0LB_0RB1RF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RD_0LA1RG_1LF0LA_0LG0RC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB1RA_1RE0LE_1LF0LG_---0LA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_1RB1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_06 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD0LB_1RE1LA_1LD1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_07 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD0RD_1RE1LA_1LE1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_08 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RE_1LG1LC_1LA1RC_---0LD_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_09 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LC0LD_1LE1LF_0RE1LA_1LD0RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_10 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LE0RF_0LA0RD_1LF1RC_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_11 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RD1RD_0LA1RE_1LF0RC_1LD1LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1RD0LA_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_13 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1LE1LB_0LA0LG_---1RE_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_14 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_0LC0RF_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_15 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_0RD1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_16 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_0RF1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_17 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_1RE1LD_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_18 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_1RE1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_19 : ~halts (TM_from_str "1RB1RC_0LC0RA_0LE0RD_1LE1LA_1LF1LG_1RB1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_20 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_0LG0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_21 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_1LG0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_22 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_0LF0RF_1RG0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_23 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LC0RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_24 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LC1RC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_25 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_0RE1LC_1RE0RA_1LG---_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_26 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1RE0RF_1RF0RD_1RA0LG_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_27 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LD_1RA0LE_0RA0RB_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_28 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LD_1RA0LE_0RF0RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2555_29 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RF1RA_1LC1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
