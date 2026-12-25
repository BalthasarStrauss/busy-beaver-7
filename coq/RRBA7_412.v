(* RRBA7_412.v — 14 machine-checked BB(7) RRBA proofs (shard 412) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_412_00 : ~halts (TM_from_str "1RB0RD_0RC0LG_0RD0RF_1LD1LE_1RA0LE_---0RB_1LG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_01 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RF0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG0RF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_0RG1RB_1RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0RA---_0RB1RF_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD1LE_1LG0RC_1LF0LA_0LD0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_06 : ~halts (TM_from_str "1RB1RB_1LC1RB_---1LD_0LE0LG_1RF0RF_0RA0LB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LC0LD_1RE1RB_0LF1RD_0LB1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_08 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1RG_1LE1LD_1LB0LF_0LE---_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RA0LE_0RA1LD_1LG1RG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LF_1LE0RA_1RE0LC_0RB1RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_11 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LD_1LE1RG_0RG0LA_---0RC_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_0LA1RD_0RF1LA_1LE1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_412_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RG_1RA0LE_0RA1LD_---1RA_1LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
