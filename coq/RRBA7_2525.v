(* RRBA7_2525.v — 30 machine-checked BB(7) RRBA proofs (shard 2525) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2525_00 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RG_1LE0RB_1LF0LF_1LC1LE_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1RC1LG_0LF1RB_1LA1RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_02 : ~halts (TM_from_str "1RB0LD_1LB0RC_0LB0RD_1RE1RC_1RF---_1LG1RF_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB1LF_0LA1RA_0LB---_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD1LB_0RA0LE_1LF---_0LB0RB_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RD_0RA0LE_---0LF_0LG0RG_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF0RE_0LB0LF_1RA1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_07 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD1LB_1RA0LF_0LC1RB_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RE_0LF1LE_0RG0LD_1RA0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_09 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD1RB_1LD0LE_1LF0LA_1RA0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RC0LD_0RE1LB_1RA1RG_1LE---_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_11 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_0LB1LB_1RA0RF_0LC0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_12 : ~halts (TM_from_str "1RB---_0LC1LE_1RC0RD_1LB0RE_0LD1RF_0RA0RG_0LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LC0LD_0LE1LD_0LF1LF_0RG0RA_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LC0LD_1RC1LE_1LA1LF_1RB0LG_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_15 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LB_1RE0LE_0RF1LG_0LA0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_16 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_0LE0LF_---1LA_0RA1RG_1LG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_17 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0LF_1LE0RG_0LB1RG_1LC---_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0LG_0RE0RA_1LF---_1LG0RE_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_19 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0LA_1LE---_0LF1LC_0RB1LA_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_20 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_1LB0LC_0LA0RB_1RA1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_21 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_0LB0LG_0LE1RF_1RA---_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_22 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RB_0LB0LE_1LA0RF_1LC---_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_23 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1LG_1RE1LF_1RF0RE_0LD0LG_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_24 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RB1LD_0LE0LF_1LF---_0LC0RC_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_25 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0LD_1RG0LE_1LF1LE_1LC0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_26 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LA1LD_0LE0LG_1RC---_1RA0RE_0LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_27 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RG1RC_0RA1RF_0LA---_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_28 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA1RE_1LE1LC_0LA0RF_0RG1RB_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2525_29 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1RB_1LC1LB_1RA1RG_1LF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
