(* RRBA7_539.v — 16 machine-checked BB(7) RRBA proofs (shard 539) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_539_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---0LA_------") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LB_1LE1RD_0LF1LA_1RF0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RB_0LE0RF_1LE0LF_1LA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RC_1LB0RG_0RF1LF_1RC0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_04 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RF1LD_0LE1LG_1RC0RC_1LG1RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_05 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LA0RD_1RE---_1LB1RD_0LG0RE_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG0LD_1LE0LG_1RA0LC_0RC---_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_07 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RF_0LA1RA_1LB0LC_1RG---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_09 : ~halts (TM_from_str "1RB---_1LB1RC_1RB0LD_0RC1LE_1LA1LF_0LG1LC_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_10 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LC_1RA0RG_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RA1LA_---1RE_1RF1RB_1LG1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_1LC0RG_0LA0RF_---0RB_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_13 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_0RE0RB_1LC1LG_1RD0LE_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RG_1LE1RE_0LF1RF_1RF0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_539_15 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RC_1RE1RB_1LD0LA_---0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
