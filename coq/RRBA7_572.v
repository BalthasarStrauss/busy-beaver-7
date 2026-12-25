(* RRBA7_572.v — 10 machine-checked BB(7) RRBA proofs (shard 572) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_572_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0RF_1LF0LC_1LG0LG_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_01 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0LF_1LE1RG_0RC1LA_0RE0LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_02 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RA_0LD0LB_1LG1LF_1LC0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_04 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RG0LD_0RE0LF_1LA1LA_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_05 : ~halts (TM_from_str "1RB1LC_1LC---_0RF0LD_0LE1LD_1LC0RC_0LG1RG_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RG_1LE0LC_0LF0RE_1RF0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE1RG_1RD1LA_1LD0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_08 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RE0LD_1LA---_1LB0RF_1RE1LF_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_572_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RG0RF_---1LG_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
