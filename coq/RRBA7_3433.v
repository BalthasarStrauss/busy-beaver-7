(* RRBA7_3433.v — 5 machine-checked BB(7) RRBA proofs (shard 3433) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3433_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB1LD_1LE0LD_0RA0LF_1LC1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3433_01 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RE1RD_1RC1LE_0LB1LF_0RA0LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3433_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LD_1LE0RF_1LC1LE_---1RA_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3433_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3433_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RA_1LF0LF_1LC0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
