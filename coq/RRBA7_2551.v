(* RRBA7_2551.v — 30 machine-checked BB(7) RRBA proofs (shard 2551) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2551_00 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF1LD_---0RA_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LD1RD_1RA0LE_0LA1LF_0RG1LD_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_0RA1LC_1RF1RC_1LA0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1LB_1LE0LG_0RA0LC_0LD1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_04 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RD_1RA0LE_0LD1LF_0RG0LA_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_05 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LD_1RA0LE_0RA1LD_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_06 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LD_1RA0LE_0RA1LD_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_07 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RA1LD_1RE0LF_0RF1RA_0RA1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_08 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1LD_1LC0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_09 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RB1LD_1RA0LE_0RF0RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_10 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF1LD_1RA0LE_0RC1LD_0RA0LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RG1RD_1LD0LE_0RC1LF_1RA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LG_1LF1RE_---1LF_1LB0RA_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LA1LD_0RE1LB_1LC0RF_---1RD_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_14 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RE_1LB1RG_1RF0LA_1LD0LF_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_15 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0LB_1RG0LF_1LC0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_16 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE0LG_1RF0LD_1LC1RB_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_17 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RG_1LE1RF_0LF0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_18 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0RA1LC_0RF1RC_1LG1RF_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_19 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LD_1LE1LG_0RF1LA_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_20 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1LD_1LC0RG_1LF1LA_0RD0LC_0LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_21 : ~halts (TM_from_str "1RB---_1LC1RD_1LG0RB_0LE1RC_0LF1LE_1LB1LC_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_22 : ~halts (TM_from_str "1RB---_1LC1RF_1LC0LD_1LE1LF_0RB1LA_1LD0RG_0LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_23 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LE0RF_0RC1LB_0LC1RG_0RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_24 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LE0RF_0RC1LB_0LC1RG_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_25 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_1LG1LC_0LF1RC_1LF0LD_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_26 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LF_1RE1RB_1LF1RG_0RE0LB_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_27 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RD_1RG0LE_0RA1LF_1RC1LD_1RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_28 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2551_29 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1LE0LF_1RB0LF_0RB1LG_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
