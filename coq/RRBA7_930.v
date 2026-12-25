(* RRBA7_930.v — 30 machine-checked BB(7) RRBA proofs (shard 930) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_930_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1RC_1LE0LG_0RF1LD_0RA1RG_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LC_0RE1LC_1LG0RA_1LE1LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0RF_1LB0RA_1LD0LC_1RC0RG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_03 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA1LC_0LG0RE_1RD0RF_1RE0LB_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD1RG_1RE---_1LB1RA_1LG0RD_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_05 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD---_1LE1RA_0LG0LF_0RC0LE_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_06 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD0LB_1RA0RD_1LB1RD_1RC0LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_07 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD---_0RG0LE_1RA0LF_0LD1LD_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0LE_1RA1LF_1LC0RF_0RG0LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_09 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD0RC_0RE0LA_1LF0RC_1LA1LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RD_1LE0LF_1RA1LF_1LA---_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_11 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RA_0RE1RD_1LC0RD_0LE0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_0LE0LG_1RF1RE_0RF0RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_0RA0LF_1LC1RA_1LG1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_0LE0LG_0LF0RF_1RC1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_15 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RD0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LF0RC_0RB0LF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_17 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_1LA1LG_1LA0RF_1RE0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RG_1LE0LA_1LA---_0RB0LD_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_19 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_0LG0RF_0RA1LE_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_20 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD0RF_1LE1LB_1LB1RA_---1RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0LE1LA_1RF---_1RC1RE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_22 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LB_1RF1RE_---0RB_0LG0LF_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_23 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LF0LD_1RA0LB_0RA0RD_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_24 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_25 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_1LG0LC_0RA0RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_26 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LG_1RE1RA_1RC---_1RG1LC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_27 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LF_0RG0LC_1RB1RF_1RA0RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_28 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RE_1LA1RG_0LA0LF_1LA0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_930_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF1RB_1RA1LG_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
