(* RRBA7_3496.v — 5 machine-checked BB(7) RRBA proofs (shard 3496) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3496_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1LE0RG_0LA1RG_0LC0LB_0LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3496_01 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LB0LD_1LE0LD_0LF0LC_1LG0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3496_02 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LB0RD_1RA1RE_0LB1LE_---0RG_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3496_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1LA0LE_1RF1LG_0RD1RB_1LF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3496_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LC0RF_0RA0LD_1RG---_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
