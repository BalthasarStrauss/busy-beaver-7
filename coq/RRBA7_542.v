(* RRBA7_542.v — 18 machine-checked BB(7) RRBA proofs (shard 542) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_542_00 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LE1LA_---1LB_1RE0RF_0RG0RG_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0LB_0RA1LF_0RD0LG_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_1LB0LF_0LE1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1RE1LE_0LA0LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_05 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD1RC_1LB1RD_0LG1LF_1RA0LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_06 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RC_1RE0LC_1RF0LD_1LG0LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1LE1RE_0LF0RC_0RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_08 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD1RF_0LE0LB_1LA0LC_0LG0RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_09 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LE0RF_0RC1LB_0LC1RG_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RA---_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_11 : ~halts (TM_from_str "1RB1LA_0RC0RC_1RD0RE_1LD0LA_0LF1RE_0RD0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_1LG0LC_1LF0RG_1RE---_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_13 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD---_1LE1RE_1RA0LF_0RA1LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LB_1LG1RE_1RA0RG_1LD---_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_15 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RD_1LE1LF_0RF0LB_---1RG_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_16 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RG1LD_1LE0LC_0LF0LF_0RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_542_17 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0LD_0RF1LE_1RG0LD_1RF0RG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
