(* RRBA7_610.v — 20 machine-checked BB(7) RRBA proofs (shard 610) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_610_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0LE_0RF1RB_1RG0LC_1LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_0LE1LG_1RC0LD_1RA0RE_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LB1RC_1LG0RF_1RB0RA_0LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_0LB0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LB_1RB0LF_0RB0RA_1LA0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD---_0LE1LA_1LF0RD_0LG0LF_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RC0LD_---0LE_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_08 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_0LE1RD_0RC0LA_1LA1LG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_09 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0LA_1RF0LE_---1RA_0RG0LC_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_10 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LF1LD_1RE0LE_0RE1LA_0LG1LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_11 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RC1RD_1LE1RF_1LE1LF_1LA0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1RF_1LE0LB_1RC0LA_1RG1RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE0LD_1LA0LE_0RD0LF_---0RA_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_15 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_0RG1LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0LD---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_0LB---_1LA0LG_1LG1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_18 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LG1LD_1LE1LF_1LA1LE_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_610_19 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RA0LD_1LE1LG_1RB1LC_---0LB_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
