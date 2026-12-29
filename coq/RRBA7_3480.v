(* RRBA7_3480.v — 5 machine-checked BB(7) RRBA proofs (shard 3480) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3480_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0LD_1LC1RF_1RE1RD_1LG---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3480_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RF_0LC1LA_1LF0LG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3480_02 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD1RF_1LE0LD_0LA0LG_0LA0LD_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3480_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_1LE0LD_1LF0LB_1RB1RG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3480_04 : ~halts (TM_from_str "1RB0RC_0LC1LE_0RE1RD_1LB---_1RF0RG_0LB0RG_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
