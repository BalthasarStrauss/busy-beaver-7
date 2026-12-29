(* RRBA7_3420.v — 5 machine-checked BB(7) RRBA proofs (shard 3420) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3420_00 : ~halts (TM_from_str "1RB0RF_0LC---_1LF1LD_1LE0LF_1RD1RC_1RG0LC_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3420_01 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RE1LD_0LB1RG_1RF0LG_0RD---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3420_02 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1RA_0RD0LE_1LB1LG_1LB0LC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3420_03 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RC_1RE0RB_1RF0LF_0LA1LG_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3420_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD---_0LF1RE_0RA0RD_0LB1LE_1RF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
