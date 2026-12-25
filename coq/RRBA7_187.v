(* RRBA7_187.v — 5 machine-checked BB(7) RRBA proofs (shard 187) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_187_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_1RE0RA_1LF0LE_1RD1RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_187_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LG_0LE0RE_---0LF_1RA1LF_0LF1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_187_02 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RE0LD_1LC0RB_0RA1LE_---1LG_0LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_187_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_1LE1LG_1RA0LA_0LB0RA_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_187_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RF1LD_1LE1LF_1RC---_0LE0RA_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
