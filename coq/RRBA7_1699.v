(* RRBA7_1699.v — 5 machine-checked BB(7) RRBA proofs (shard 1699) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1699_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1699_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LA0LD_1LE0LG_1LC0LE_1LD1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1699_02 : ~halts (TM_from_str "1RB0LD_0LC0LA_---1LD_1LE0LG_0RF0RC_1RB1RF_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1699_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE1RD_---0RB_1LF0LC_0LG0RA_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1699_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LC0RE_1LE1LF_0LA---_0LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
