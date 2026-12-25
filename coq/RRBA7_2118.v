(* RRBA7_2118.v — 30 machine-checked BB(7) RRBA proofs (shard 2118) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2118_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RE_1LG1LC_0LG0LF_0RB0LD_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_01 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_02 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG1LD_1LA0LF_1RB1RE_1LA---_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_04 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_1LG1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_05 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD1RD_1LB0LE_1RC1RF_1RE0LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE0LA_1LD0RA_1RA0RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RG0RE_1LA---_1LC1LB_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RF_0RE1LA_1RE0RB_0LG---_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_09 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RA0LD_0RE1LA_0RB1RG_0LB1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_10 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_0LE1LC_0RE1RF_1LD1RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0RD_1LF1RE_0RF0RG_1LA1RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_12 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RA_1LB1LE_---0LF_1LG1LD_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_13 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LF1LG_---0RG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RA0LD_1LE1LG_1LA0LF_0LC1RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LD_1LE0RF_1LC1LG_0LD1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_16 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_0LE0RG_0LG0LF_1RB0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_17 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LF1RE_1RF0RB_1LG---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_18 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RA1LD_0LE0LB_0LF0LC_1RC1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1RE1LE_1RA0LG_0RB---_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_20 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_21 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_1LE0RA_1RA1LF_0LD0LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_22 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RB_0LE---_0LF1LE_1LG0RA_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1RC0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_24 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_25 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF1RB_1RF1LG_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_26 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA0LD_1LC0LB_1RD0RF_1RC0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_27 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---1RE_0RF1RC_1LE1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_28 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG0LE_1LB0LF_1LB---_0RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2118_29 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RE_0LE0LB_1LA0LF_1LD1RB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
