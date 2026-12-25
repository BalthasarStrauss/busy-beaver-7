(* RRBA7_375.v — 10 machine-checked BB(7) RRBA proofs (shard 375) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_375_00 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_0RC1RD_1LF0RF_1RD1LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_01 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LD_1LE0RA_1LF1LC_0RD1LB_0LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RE_0LC1LE_1LB1LF_0RA---_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LB0LG_1RB0RC_0LF1RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_04 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LA_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_05 : ~halts (TM_from_str "1RB0RA_0RC0RE_1RD1LG_1LE1RD_---1LF_0RD0LC_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LD1RB_1LF1RE_---1LC_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0LB0LG_1RA0LF_---1LE_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0LD_1LE1RA_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_375_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RG_0LE1LA_1RF0RD_0RE0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
