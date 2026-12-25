(* RRBA7_517.v — 20 machine-checked BB(7) RRBA proofs (shard 517) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_517_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RE0LD_0LE1RG_1LF0RG_0LB---_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_1LE1RC_1RA---_1LB1RF_0RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_02 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_---0RE_1LF1RE_0LA1LG_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LB1LD_1RE1LD_---0RA_1LB0RF_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE1LF_0LC1LE_0RG1RB_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RA1RD_1LF0RE_0LD1RC_0RB0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RC_1LA1LE_0RB0LD_0LG0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_07 : ~halts (TM_from_str "1RB0LB_1LC0LA_1LD1LA_1LE0LC_0RF0LG_0RA1RE_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_08 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LC1RD_1RA0LE_---1LF_0RC1LD_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD1LB_1LE---_1RB0LG_0RB1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_10 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RC1LG_0LB0LE_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_11 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RF_1LB1LA_0LB0LC_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LF_1RB0RE_0RD1RG_---0LE_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RC_0LB1LA_1LB0LD_1RG0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_14 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LB0LF_0RE1LG_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_15 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG0LE_1LB1LF_0RB---_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_16 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC1LE_1LE0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_17 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1RE1LE_0LA0LF_0LG1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RA_0RE0LA_1RB0RG_1RC---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_517_19 : ~halts (TM_from_str "1RB1RD_1LC1LC_1LD1RA_1RC0LE_---1LF_0RG1LD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
