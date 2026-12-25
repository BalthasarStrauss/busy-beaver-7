(* RRBA7_968.v — 30 machine-checked BB(7) RRBA proofs (shard 968) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_968_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LA0LG_0RA0LG_1RC0LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_01 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD0RD_1LA1RD_0LF0LA_1RD1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_02 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_0LA0RA_0RG1RF_1LA0RE_0LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_03 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RF_1LG0LE_0LA1RA_1RC1RB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1LG1LE_0RB0LA_1RB0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LD_1LG0LD_1RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LB1LA_1RG0LA_0LF0LD_1RF0RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RD_1LE0RF_1LA0LD_0LB0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_0LE0LB_0LA1LG_1LA1LE_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_09 : ~halts (TM_from_str "1RB1RB_1RC1LB_1LD0RC_1LF0LE_---0RA_1LG1RE_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA1LB_1RE0RA_0LF0LG_---1RC_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_11 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE1RB_0RF0RG_0RC1RF_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1LD_0LE1LE_0LF0LC_0RG0RB_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LF_1LB---_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1LE1RD_1LF0RA_0LA0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_15 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LA1LD_0LG0LE_1RF1LF_0RG1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_16 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LC_1RA1LC_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_17 : ~halts (TM_from_str "1RB0LE_0LC1LC_1LG1RD_1LA0RC_0LF---_0RF1RC_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_1LG0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_19 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_1RE0LE_0RE1LA_0LG1LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_20 : ~halts (TM_from_str "1RB0LG_1LC0LD_---1LD_1RE1LE_0RF0LB_1LG1RA_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_22 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0LD_1RD0RB_1LD1LF_1LA0LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_23 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RA1LD_1LE0LC_1LF1LC_1LG0RF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_24 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_1RG1LB_0LA0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_25 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD1RF_1LE1LB_---1RC_1RC0LE_0LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_26 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_1LG1LD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_27 : ~halts (TM_from_str "1RB0RD_0RC1LB_1RD0LF_0LE1RC_0RE1LC_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_28 : ~halts (TM_from_str "1RB0RD_1LB1RC_0LF1LA_---1RE_1LF0RE_1LC1LG_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_968_29 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE1LD_1LE1LC_1LF0RA_0RG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
