(* RRBA7_797.v — 5 machine-checked BB(7) RRBA proofs (shard 797) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_797_00 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RB_0LE0LF_1RA0LD_1RE0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_797_01 : ~halts (TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_0RF1RD_0RG---_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_797_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1RD_0RB1LA_1LD0LD_1RE1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_797_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LB1LD_0RG1RF_1LE0RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_797_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_1RF0LE_1LF1LE_1LC1RA_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
