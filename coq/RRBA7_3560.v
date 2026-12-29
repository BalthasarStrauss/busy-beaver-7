(* RRBA7_3560.v — 5 machine-checked BB(7) RRBA proofs (shard 3560) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3560_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LF_1LA0RA_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3560_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD1RC_1RE1RB_1LA0RA_1LB1LE_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3560_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD1RE_0LA0LA_0RF0RG_1RA0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3560_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0RB0LA_1RF1LG_---0RD_0RG0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3560_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_1RB0LB_1LA0RF_1RG0LF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
