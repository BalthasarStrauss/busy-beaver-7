(* RRBA7_432.v — 17 machine-checked BB(7) RRBA proofs (shard 432) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_432_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0LB_1LE---_1LF0RF_1RG0RE_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_01 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RG_1LE0RC_0LD0LF_0LE1RB_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_0LE1LB_0RE1RF_1LC1RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_03 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RE_0RB1LE_1LA0RC_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_0RA1LE_1LG0LC_1LA0RF_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_06 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RF1LD_1LE0RA_0RF0LF_0LG1RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LD_1LE1LA_0RD0LG_---1RA_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_08 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RG_1RE---_1LA1RC_0RE0LG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_09 : ~halts (TM_from_str "1RB1RG_0LC0LA_1LA1LD_1LE0LB_0RF0RE_1LB1RF_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RD_1LE1RG_0RC1LA_1RC0LE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_1LE0LB_1LB0RA_1RA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1RF_1LB0LB_0LA1LF_1LD0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_14 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1RG_1LA1RB_0RF0LE_0LC0RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_15 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE0RC_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_432_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RA_0RB1LE_1RF0LD_1RA1RF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
