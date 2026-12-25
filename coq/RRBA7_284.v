(* RRBA7_284.v — 15 machine-checked BB(7) RRBA proofs (shard 284) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_284_00 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RF0LD_0RE1LA_0RB---_1RA0LG_0RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE1LD_1LB0LD_1LA0LF_---0LE_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RC1RD_1LE1RF_0LC1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_03 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE1LD_0RA0RB_1RA0LD_1LC1RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RE0LD_0RC0LC_1RA0LF_1RE1LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RG_1RA1LE_0RC1LA_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1LG1LE_0RB0LA_1RF0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE0LF_1LA0RB_0LE1LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RE1LE_0LC0RD_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_09 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LD0LD_1LE1LB_1RF1LA_0LA0RB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD0LB_1LE1RA_1RF---_0RF0RG_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_11 : ~halts (TM_from_str "1RB0LF_1LC0LB_1LD0RD_1RE0RC_1LF1RD_1LB0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LG_1LE0RB_0LD1LF_0LG---_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LB_0LE1RG_1LA0RB_1RC---_0RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_284_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RC1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
