(* RRBA7_2395.v — 30 machine-checked BB(7) RRBA proofs (shard 2395) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2395_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RG_0LF1LE_---0LF_1LC1LA_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RC_1LE0RB_1LF1LD_1RE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1RG_1LA1RA_1RD1LF_0RC1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RF1RC_1LB1LG_0RB0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_1RE0LA_0RF1LD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_0LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_1LG0LA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE0RG_1LA1LA_1LD0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE1RG_1LC1LF_0RE1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LC1RD_1LF0RE_0LD---_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD---_1LE1RF_1LA1RA_0RE1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RE_1LD1RE_0RF1LF_1LA1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_12 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1RA_1RE---_1RF0LB_1LG0RE_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1LB_1LE0LG_0RA0LC_0LD1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_14 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_0LE0RA_0RF1LF_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RD_0LF1RE_0RA1LF_1LE0RE_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_1LG1RE_0LF1RB_0LA1LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_17 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LF1LA_---0RE_0LC0LF_0LG0LA_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_18 : ~halts (TM_from_str "1RB1LC_1LA1RA_1LD0RF_0LE1RA_0LB---_1LE0RG_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_19 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LC1RA_1RE0LA_0RB1LB_0RE0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_20 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LE0RE_1LG1RF_0RB1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_21 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RA_1LE0LF_---0LA_0RG1RF_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_22 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RF_1LE1LB_0LA0LB_---0RG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_23 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_1LF1RA_0LB1LB_0LA1RC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_24 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RG_0LE0RB_1RB0LF_0RC1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_25 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RB_1LE0LC_---0LF_1RA0LG_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_26 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LA1RD_0LA1RE_1LB0RC_1RE1LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_27 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RG_0LE1LB_1LF---_0LA1RC_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_28 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD1LF_1LE---_1RG1RF_0RE0LG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2395_29 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RG_1RA0LE_0RA1LF_1LD0LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
