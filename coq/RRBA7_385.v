(* RRBA7_385.v — 5 machine-checked BB(7) RRBA proofs (shard 385) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_385_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LE1RD_1RF1LC_0LB0RF_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_385_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LC1RB_1RF0RA_1RB---_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_385_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1LE1LC_0RE1RF_---0RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_385_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD1LD_1LE0LF_0RB1LG_0RF0LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_385_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RF_1LE0RF_0LB0LE_1LG1RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
