(* RRBA7_283.v — 5 machine-checked BB(7) RRBA proofs (shard 283) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_283_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG0LD_1RA0LE_0RC0RF_1LC---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_283_01 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0LF_1LE0RA_0RF0LC_1LC0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_283_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RD_0LE0LB_1LA1LC_0RA---_1LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_283_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RC0RD_1LF1RE_1RD0RA_0LC0LF_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_283_04 : ~halts (TM_from_str "1RB0LD_0LC0LA_---1LD_1LE0LG_0RF1LE_1RB1RF_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
