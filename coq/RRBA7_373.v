(* RRBA7_373.v — 21 machine-checked BB(7) RRBA proofs (shard 373) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_373_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LE0RA_1LF1RD_1LB1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB1LG_0LF1LG_1LB0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_1RG0LE_0LA1LB_0LD0RG_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1RG_0RB1LE_0RC1LA_1RD0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_0RB0LE_0RE1LF_0LA0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_05 : ~halts (TM_from_str "1RB---_1LC0RA_1RB0LD_0LE0RG_1RF0LF_1RC1LD_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_06 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RA_0LE1RE_1LF0LF_0RB0LG_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RE_0LC1LC_1RF0LC_1LG---_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_08 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RE_0RE0LA_1RC1RG_0RD0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF0RD_0LB1LE_0LD1RC_1RE0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_10 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1LC_0LE0LA_0RF1RG_0RA0RG_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_11 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD1LE_1RE---_1RF0LA_1LG1RD_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_12 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RF1LC_0LB0LA_---1RG_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA1LE_1LF0LC_1LA0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_14 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LD1LC_0RB0RE_---1RF_0RE1RG_1RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_15 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RD_1RF1RC_0LA0LF_1LB1LG_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_16 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RD_1LE0LF_0RA1LF_1LG---_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA0RC_1RF---_1LB0RF_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RA0LD_0RE1LC_1RE0RA_0LG---_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_19 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1LD_1LE1RF_0RD1LG_---0RA_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_373_20 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RA1RG_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
