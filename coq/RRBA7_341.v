(* RRBA7_341.v — 10 machine-checked BB(7) RRBA proofs (shard 341) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_341_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0RG0RD_1LG---_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_1LA1LE_0RG0LC_1RG0RE_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_02 : ~halts (TM_from_str "1RB0RF_0LC0LA_0RD1LB_1LE0RG_1RA0LB_1RD1RC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_0LE0LF_0LG0LA_1RE1LD_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_04 : ~halts (TM_from_str "1RB0LE_1LB0LC_1LD1LC_0RA0RD_1LF0RC_1LG---_1RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_05 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD1RF_1LE1LB_0LA0LD_1LG1RF_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_06 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LA1RD_0RG1RE_0RF---_1LB0LC_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_07 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1RB_1RE1RG_0LB0RC_0RD1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_1LG1LB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_341_09 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RG_0RE1RF_0LE1LA_---0RB_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
