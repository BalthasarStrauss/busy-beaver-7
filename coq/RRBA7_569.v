(* RRBA7_569.v — 11 machine-checked BB(7) RRBA proofs (shard 569) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_569_00 : ~halts (TM_from_str "1RB1RF_0LC0RB_0LD1LC_1LE1LD_1LA1RE_---1RG_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_1LA1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_02 : ~halts (TM_from_str "1RB1RB_1RC1LG_0RD---_0RE1RD_1LF1RD_0LB0LF_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LE1LF_1LD1LA_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RD_0LA0RF_0LB0RG_1RD---_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RD0LD_0RE0LC_1RA0LF_1RG1LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RD1RC_1LE0RC_1LA1LB_0LD0LG_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_07 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LA1LC_1RG1RE_0RB0LF_0RD1LF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF0RG_1LA0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_09 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RE1LE_0RF0LA_1RB1RA_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_569_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_1LA1RE_1RD0LA_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
