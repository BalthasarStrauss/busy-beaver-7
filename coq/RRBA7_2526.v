(* RRBA7_2526.v — 30 machine-checked BB(7) RRBA proofs (shard 2526) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2526_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0RC_1RE1RA_0LF1RD_0LD0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RA_1RE0LG_1LF0RD_1LD0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_02 : ~halts (TM_from_str "1RB1LF_0LC---_1RA1RD_1LE0RG_1LF0LE_1RG0RC_0LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RC_0LD0LE_1LA1LG_0LC1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_04 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0RC_0LD0LE_1LA1LG_0LC1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_05 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LE0RD_1RC0RC_1LF1LE_1LG---_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_06 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD---_0LE0RA_0LF0LE_1RF0RB_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_07 : ~halts (TM_from_str "1RB1RC_1LC1RB_1LD0RA_0LE1LC_1RB0LF_0LG---_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LE0LA_1RC1LB_0LG1LD_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_09 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RA1LD_0LB0LC_1RF1LB_1RG0RE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE1LA_0LF0RB_0RD1LF_0LG0LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_11 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LA0LD_1LE0RG_1RA0RE_1RD1LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_12 : ~halts (TM_from_str "1RB---_0LC1RD_1LD0LC_0RE0RG_0RF1RE_1LF0LC_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LF1RF_1RB0RG_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RA_1LB0RB_1RG0LF_0LE0LC_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_15 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_0LE1LG_1LF0LB_1RG1LB_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_16 : ~halts (TM_from_str "1RB0LB_0LC0RD_0LD1LB_1RE1RE_0RA1RF_0RG---_1LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_17 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0RB_1LE1RA_0LF---_0LC0LD_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_18 : ~halts (TM_from_str "1RB0LC_0LC1LB_---0LD_1RE1LE_0RF0LA_1RG1RE_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_19 : ~halts (TM_from_str "1RB0LC_0RC1RD_0RD1LF_1RE1RA_0LF0RG_1RD1LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_20 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LD1LB_1RE0LE_1RB0RF_0RG---_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_21 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA0LD_1LE---_0RE0RF_0RG0LF_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_22 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0RE---_0LF1LE_0RF0RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_23 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RA1LC_1LG0RB_0RF0RD_1LF0LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_24 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LG---_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_25 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LB_1LE1RG_1LA0RA_1RE0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_26 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LA0LE_0LF1LD_0RC1LF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_27 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0RF_1LB0RA_1LD0LC_1RC0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_28 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1LF_0LE---_0RF1LA_0RG1LC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2526_29 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RF_1LG1LE_1LD0LA_1RA0RC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
