(* RRBA7_558.v — 10 machine-checked BB(7) RRBA proofs (shard 558) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_558_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0RA_1RD0LD_0LB0RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1RD0RE_0LD0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_02 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1LD_1LE1RA_1RD0LG_0LB1LF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LD_1LE0RF_1LC0LG_0LD1RA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_04 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_1RC0LF_0LA1LG_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA---_1RA1LE_0RF1LA_0RG1RF_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_06 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RC_1LE1LB_0LD0LF_0RA0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_07 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1RE_0RE1LF_1RG1RC_1RA0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_08 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LE1LD_1LB0RF_1RD1LG_0LB1RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_558_09 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LG1RD_1LE1LF_1RB1LA_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
