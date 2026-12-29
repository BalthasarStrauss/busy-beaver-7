(* RRBA7_3453.v — 5 machine-checked BB(7) RRBA proofs (shard 3453) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3453_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0RE0LE_1LA1RF_1RB1LG_0LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3453_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1LF0RG_1RB0RG_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3453_02 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0LF_1RE1LD_1LC0RA_1LC0LF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3453_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RG0LE_1LF0RB_1RD0LF_0RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3453_04 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0LG_1LE0LF_1RF---_1RA1LD_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
