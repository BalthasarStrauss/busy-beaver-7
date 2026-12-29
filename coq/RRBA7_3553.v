(* RRBA7_3553.v — 5 machine-checked BB(7) RRBA proofs (shard 3553) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3553_00 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LD0LB_1RE0RD_0LF1LE_1LG0RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3553_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LB_1LC0LD_0RE0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3553_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB0LA_---1RF_1LC0RB_0RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3553_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LG_---0RD_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3553_04 : ~halts (TM_from_str "1RB1LB_0LC---_0LF1LD_0LE0RA_1LF0RG_1LG0LA_1RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
