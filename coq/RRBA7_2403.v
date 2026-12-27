(* RRBA7_2403.v — 5 machine-checked BB(7) RRBA proofs (shard 2403) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2403_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD1LA_1RE0RD_1LC0RD_0LE0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2403_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LD_1LE---_0LF0RA_1RE1LF_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2403_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE0LD_0LB0LF_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2403_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1RC_0LB0LG_1RB1LA_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2403_04 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD0RA_1LE---_1RB0LF_1LG0RD_0LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
