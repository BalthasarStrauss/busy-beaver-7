(* RRBA7_787.v — 5 machine-checked BB(7) RRBA proofs (shard 787) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_787_00 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD0RD_1RE1RA_1LF0RD_1LB0LF_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_787_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_0LE1RG_0RB0RF_1LD---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_787_02 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RA_0RC0LE_---1LF_1LB1RD_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_787_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE1RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_787_04 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
