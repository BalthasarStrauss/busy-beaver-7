(* RRBA7_957.v — 5 machine-checked BB(7) RRBA proofs (shard 957) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_957_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0RB_0LB1LF_0LA0RG_1LD1RB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_957_01 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RA_1LC0LG_1LC0LF_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_957_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_1LE0RB_---1LA_1RD0LF_0RD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_957_03 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LE_1RE0RA_1LC1RF_1LB---_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_957_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD---_1RF0RE_0RC1LC_1LA1RG_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
