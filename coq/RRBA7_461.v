(* RRBA7_461.v — 18 machine-checked BB(7) RRBA proofs (shard 461) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_461_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_0RE0LE_1RF0LD_1RA0RB_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_01 : ~halts (TM_from_str "1RB0LG_0LC0LB_1LF1LD_0RE---_0RF0RF_1RG0RA_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LF0LD_0RA0LC_1RA0RA_1LG1LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RB_1RE1LF_1LF0RB_---1LA_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LD1LE_1RC0LA_0RG1LE_1RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_05 : ~halts (TM_from_str "1RB0RG_0LC0LG_0LA1LD_1RE---_0RC1RF_1LG0RE_0RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RB_0RG1LF_0LA0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_0RB0LF_1LE0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_08 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_09 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RA0RD_1RE0LF_1LD0RC_1LG0RF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LE---_0LB0LC_1RB1LG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RG_1LB0RA_1LF1RD_1RD0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_12 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LC0RB_1LE0RF_1RG1LF_0LE1RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_13 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LG1LC_0LF1RC_1LF0LD_1RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_14 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RA1RD_1LE0RD_1LG1LF_1RD---_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_15 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LA1LE_0RG0RF_1LA1LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_16 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RF_1LE1RB_0RF0LB_1LE1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_461_17 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA1LC_1LE1RA_0RB1LF_0RA0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
