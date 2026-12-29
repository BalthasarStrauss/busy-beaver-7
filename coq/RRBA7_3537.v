(* RRBA7_3537.v — 5 machine-checked BB(7) RRBA proofs (shard 3537) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3537_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LE_1LC---_1RA1LE_1RG0RG_0LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3537_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD0LC_1LE0LG_0RF---_1RA1RA_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3537_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LA_1LF0RA_1RB---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3537_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB0RB_1RF0LE_1LA0LG_1RB1RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3537_04 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1LE1LD_0RF1LF_0LD1LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
