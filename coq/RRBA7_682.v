(* RRBA7_682.v — 30 machine-checked BB(7) RRBA proofs (shard 682) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_682_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---1RG_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_01 : ~halts (TM_from_str "1RB---_1LC0LE_0RE0LD_1LE0LG_1RF1RE_1RA0RB_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_0LC0RB_1LG0RA_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_03 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RA1RE_0RD---_1LB0LG_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_04 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_1RD1LE_0LF0LC_1RC1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LA1LG_0RA1LG_1RC0LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_06 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD---_0RA1RF_1LF0LG_0LA0LD_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0LF0LC_0RF0RG_1RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_08 : ~halts (TM_from_str "1RB---_1LC0RB_1LG1LD_1RD0RE_1LB0RF_0LB1RB_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RF_0LA1LG_0RE1RF_1LC1RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RC1RD_1LE1RF_1LE1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_11 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0RF_1LE1LD_1RC1RE_0LC1RA_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_12 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LF0LD_0LE---_0RB0LB_1RG1RF_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RG0LD_1LE1LF_0RF0LF_0RB0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LB0RF_0LD0LC_1RD1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_15 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RA_1LE1LF_0RA0LF_1RC0LG_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RF_1LA0LB_1LD0LG_1RB1RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_17 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0LE_---1LE_1RF1LF_0RB0LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_18 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0RF_---0LA_1RD1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_19 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE1RD_0LE1RC_0RC1LF_---0LG_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_20 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0RC_1LB---_0RD0LE_0LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_21 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_---0RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_22 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RC_0RE1LF_1RC0LD_0LG1LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_23 : ~halts (TM_from_str "1RB1RB_0RC1RC_1LD1RC_1LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_24 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0LE_1LF0RE_1RD1RG_0RG0LC_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_25 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0RC_1RG0LF_1LC0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_26 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF0LD_0RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_27 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1RG_1LA1RA_0RA1LF_0LA1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_28 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LC_1LA1LG_1RF0RE_1LC1RB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_682_29 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RA0RC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
