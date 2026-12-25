(* RRBA7_468.v — 11 machine-checked BB(7) RRBA proofs (shard 468) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_468_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1LD0LE_0LG1LA_1LB1RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0RG_0RB0LE_---1LF_1LG0LA_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE1RD_0RC0LE_0RA1LB_---1RG_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LG1LA_0RB1LE_0LF1LC_0RA---_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0LE_0RA1LB_1RA1RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_06 : ~halts (TM_from_str "1RB1LF_0LC---_1RA1RD_1LE0RG_1LF0LE_1RG0RC_0LD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_07 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LE_1RG1RC_0RF1LC_1RF0RD_1LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_08 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RD0LB_1RB0RC_0LF0RG_0LG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_0LA0RB_0RC1LA_1LG1RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_468_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LC0RB_1LF1RG_0RC1LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
