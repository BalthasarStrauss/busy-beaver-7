(* RRBA7_2536.v — 30 machine-checked BB(7) RRBA proofs (shard 2536) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2536_00 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RG_1LE---_0RA1RF_1RE0LF_1LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_01 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_0LG0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LC---_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_03 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LC0LD_0LG0RE_1RF---_1LC1RA_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_04 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RA_1LE0RA_1RD0LF_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE1LE_0LE0LF_1LG1RC_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LG_---1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1LB0RE_1RB1RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LG---_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_09 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_0RF1LD_1RG1LD_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_10 : ~halts (TM_from_str "1RB1RE_0RC1LF_0RD1RG_1RE1LB_1LF1RF_1RA0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_11 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_1LE0LG_1LB0LF_0RB0RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_12 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RE1LD_1LB0RF_1LE1RF_0LG0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_14 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE1LD_0RE---_1LF0RA_1RE0LB_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LE0LB_1RA0RA_1LF0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD1RD_0RG1LE_1RF0LB_0RA1RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LB_1LD1RE_1RA1LG_0RG---_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_18 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA1RD_0LB1LE_---0LB_1RC1RG_0RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_19 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RA0LD_1RE1LE_0RB0LA_0RG---_1LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RA1LD_0LE1LE_0LF0LC_1RE1RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LD_0RF1LE_1RA0LC_0RG1RF_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_22 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LF_1LE0RF_0RB0LE_1RG1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC0RF_1LF1LC_1RB0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_24 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE0LG_1LF0RB_1LA1LD_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_25 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RE1RA_1RF0LG_0LB0RC_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_26 : ~halts (TM_from_str "1RB---_0LC1RE_0LA1LD_0RB0LF_1LF0RC_1LG1LE_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_27 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LB_1LE0LF_1LF0RB_1LG1LE_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_28 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_0RD1LA_1LF0RB_1LC1LE_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2536_29 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0RG_1RG0LF_1LC0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
