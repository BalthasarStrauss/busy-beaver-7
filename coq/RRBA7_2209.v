(* RRBA7_2209.v — 30 machine-checked BB(7) RRBA proofs (shard 2209) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2209_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0RA_0LD0LE_0RB1LF_1RA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_01 : ~halts (TM_from_str "1RB1RG_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_02 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LF1LB_1RA---_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_03 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LC1LG_1LF---_1LA0RF_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_05 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LF_---0RA_0LG1LA_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1RD_0RA1LE_---1LF_1RA0LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_07 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LG_---1RF_1RC1RG_0RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RE0LD_0RE1LC_1RA1RC_1LG1RG_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD0LF_1RE1LE_1LA0RF_---0RB_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_0RF0LB_0RF0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_11 : ~halts (TM_from_str "1RB0RB_0LC1RG_---0LD_1LE1LG_0LF1LA_0RA1LC_1LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_13 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LF1LA_0LC1RE_1RB0RB_0LA1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_14 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1RA_0LD1LB_0LB1RF_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_15 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LF1LD_0LE---_1LB0RG_1RE1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_16 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_0RC1LE_1RF0LD_1RG1RE_1RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_17 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LG1RD_1RA1LE_0LA1LA_---1RG_0LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_18 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF1RD_1RC0LE_0RA1LD_1LC1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_19 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_1LF1LG_1RB---_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_20 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LG0LD_0RE1LF_0RA---_1LA0LC_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_21 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1RE1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_22 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RF0LD_0LE0RF_0RC0LB_0RA1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_23 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_24 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LF_0RD0LF_0RG1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_25 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RG1LD_0LE0LF_1RF---_0RG0LC_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_26 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_27 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_1LB1LG_1RF1RF_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_28 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LD_1LE1RA_1RG0LF_0LG1LE_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2209_29 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LE1LD_1LC1LA_1RB1LG_---0RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
