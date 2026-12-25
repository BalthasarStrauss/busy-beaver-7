(* RRBA7_520.v — 20 machine-checked BB(7) RRBA proofs (shard 520) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_520_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_0LE0LD_1RE0RF_1LD0RG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RG_1LF0LE_0RF1LD_0RB0RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1RF_0LA1RE_0RG1LB_0RD1RD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1RE0LG_0LB1RA_1RE---_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_04 : ~halts (TM_from_str "1RB0LG_0LC1LD_0RC1RD_1LE1RF_0LC1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LE1RD_1LE---_1LF1LD_0RG0LB_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_06 : ~halts (TM_from_str "1RB0LB_0LC1LG_0RC1RD_1LE1RF_0LC1LF_1LA0RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_07 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LA1LE_0LG0LF_0RB0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_09 : ~halts (TM_from_str "1RB0RC_0LC0LE_1LF0LD_1LE0LA_1LB---_1RG0RF_1LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_11 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RC_1RC1LE_0LA0LF_1LB1LG_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1LG_1LE1RD_---1LF_0RA0LC_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_13 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RA_1LB0LD_0LF0RC_0LG1LF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_14 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE0RG_1LF0RB_1LA1LD_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_15 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE1RG_0LE0LF_0LD1RC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_16 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0RA1LC_0RF1RC_0LB1RG_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_17 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RD_0LE1RG_0RF0LF_1LA0RF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1RE0RG_1LF0RB_1LD1LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_520_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_0LE0RC_1RE0RA_1RC---_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
