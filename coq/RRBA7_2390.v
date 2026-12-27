(* RRBA7_2390.v — 30 machine-checked BB(7) RRBA proofs (shard 2390) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2390_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1RA0RC_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_1LB0RA_1RF1LF_1LC1LE_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC1RD_0RG1LE_0RC0LF_1RA0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LG_---0LA_1LA0RF_0RA0RB_1LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_04 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE0RG_1LA0RB_1LD0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LB_1LA1RA_1RE1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_06 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0RE_1LA1RA_0RC1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LA_0RE1LA_1LA1RA_---0LG_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0RE---_1RF1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_09 : ~halts (TM_from_str "1RB0LF_1LC1LC_0LD0LB_1RE1LE_1LF0RG_1RD1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_10 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD0LB_1RE0RD_1LA0RA_1LE1RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1RE0LA_1LA1RB_0RF1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_12 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD1RD_1LE0RB_---1LF_1LB1RA_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RC1LA_0RF---_1LA1RA_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_14 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB1RG_1LF1RE_1RA0RA_0LE1LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_15 : ~halts (TM_from_str "1RB0RC_0LC1RB_0RA0LD_1RE1LF_1RA---_1LD1LG_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_16 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RD_0RE0LG_0LF1RF_1RC1RA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_17 : ~halts (TM_from_str "1RB0RC_1LA0RD_0LF0LD_1RE---_1RF1LF_1LG0RA_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LC0LG_0RA---_0RC1LD_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_19 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1RE0LF_1RG1RD_0RC1LD_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_20 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_21 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LG1RA_0RG0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_22 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE1RD_1RE0LE_0RA1LB_---1RG_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_23 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RF_1RB0LE_1LA1LB_1RD1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_24 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB1LF_0LA1RA_0LB---_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_25 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_1RF0LE_1LB1LC_1LE0RD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_26 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RE0LD_0LC0LC_1LF1RG_0LB---_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_27 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LD1RC_0LA1LA_---0RF_0RG0LG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_28 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RG_0LA1LE_0LC1LF_1RC---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2390_29 : ~halts (TM_from_str "1RB1LC_1LA0LC_0RD0RE_1RG0LB_1LF---_1LD1RD_0RF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
