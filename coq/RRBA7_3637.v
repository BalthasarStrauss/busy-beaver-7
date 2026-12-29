(* RRBA7_3637.v — 5 machine-checked BB(7) RRBA proofs (shard 3637) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3637_00 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD0RA_1LE1RG_1LB0LE_---1LA_1RC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3637_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LA0RG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3637_02 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_1LE0LD_0RB1LC_1RE1RG_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3637_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_0RE1RA_0LB1RF_0RG0RA_0RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3637_04 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RC_1LA0LE_1LF0LF_0LC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
