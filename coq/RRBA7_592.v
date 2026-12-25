(* RRBA7_592.v — 19 machine-checked BB(7) RRBA proofs (shard 592) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_592_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_0RE0RF_1RE0RB_1LC---_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_0LD1LF_1LF0LE_---0RF_0RG0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_02 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LA1LD_0RE1LG_---1RF_1LD0RB_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LB0LF_1RB0RF_0RG0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_04 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE1LA_1LC1RF_0RA0RE_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_05 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RC_0LF0LE_0RB1RG_1LG---_1LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_0RG---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RA0LG_1RD1RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_08 : ~halts (TM_from_str "1RB1RD_1LB0LC_0LD1LC_0LE0RA_0RF0RG_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_0LB1LF_1RF0RA_1LG0LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0RD_1RE0LF_1LF1RE_0LG1LD_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LE0LD_0LB1LG_1RB0LA_0RF0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LE1LD_0LC1LC_0RF0LG_---1RA_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_13 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RF_1LG1LE_1LC1LA_1LD1RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_14 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LF_1RE0RC_1LC1RF_0LB0RA_0RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_15 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LE---_1LA0LA_0RB1RF_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_16 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RG_1RA0LE_0LD0LF_1LD0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA0LB_0LD1RA_0RA0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_592_18 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1LC_1LA1LE_1LF0RG_1LD0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
