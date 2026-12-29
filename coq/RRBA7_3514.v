(* RRBA7_3514.v — 5 machine-checked BB(7) RRBA proofs (shard 3514) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3514_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RB_0RG---_0LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3514_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1RD_0LA0RE_1RF0LC_1RC0RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3514_02 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RG_1LE1RA_0LB1RC_0RD0LE_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3514_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1RE_1RE---_1LF0RA_0LC1LA_0LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3514_04 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1LD_1LE0LC_1RA0LD_0RE0RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
