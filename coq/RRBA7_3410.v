(* RRBA7_3410.v — 5 machine-checked BB(7) RRBA proofs (shard 3410) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3410_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LA_1RA0LG_0RD---_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3410_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_1LE0LD_1RA0LG_1RC1RF_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3410_02 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD1LE_1LC1RA_1RF0LB_---1RC_0LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3410_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1LE0LF_1RF---_0LA0LA_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3410_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD0RF_0LE1LD_0RB1LE_1LA0LD_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
