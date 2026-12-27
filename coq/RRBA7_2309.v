(* RRBA7_2309.v — 30 machine-checked BB(7) RRBA proofs (shard 2309) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2309_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RB0LD_0LC1RD_0RF---_1LG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_01 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1RD_1LA1RC_1LF1RG_1LG0LF_0RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RG_0RE1RF_0LF0RF_1LA0LA_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LC0LD_1RA1RE_0RB0LE_0RG1RD_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RD1LD_1RE0LE_1RA1LE_0LG1RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_05 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LD1LB_0RE1LD_1RE0RA_---0LG_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_06 : ~halts (TM_from_str "1RB1LF_0LC1RA_0LA0LD_1LE0RG_1RA0RE_1RD1RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_07 : ~halts (TM_from_str "1RB---_1LC1LB_1RF0LD_0LE0LB_1LF1LC_1RG0RG_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_08 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RB_1LE0LC_---0LA_1LD1RG_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_09 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0RB_0RA1LA_1RG0LB_0LB0LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_1RA1RE_0LF0RC_---1LG_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RA_1LE1LD_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_12 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_0LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_1LG1LC_0LF1RC_1LF0LD_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RF_0RC1LE_1LD0LD_0RD0RB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_15 : ~halts (TM_from_str "1RB0RF_1LC---_1RF0LD_0RE1LC_1RA1LG_1RG1RC_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_16 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RD_0RA0LE_---0LF_0LG0RG_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_1RB1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_18 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LD_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_19 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_20 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1RE0LF_1LD1LG_0RC---_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0LE0RB_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE1LD_1LC---_1RF1LA_0RA0RC_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LA_1LF1RE_0LF1RB_1RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LC1RE_0LC1RB_1LG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_25 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LF0LD_1LE0RG_1LC0LA_0RG---_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_26 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_1LG0RA_0RG---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_27 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1LC_---0RE_1RF1RG_1LB1RA_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_28 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE1LB_1RF0RG_0LD0RC_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2309_29 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_1LE1RE_1RF0LG_0LG1RD_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
