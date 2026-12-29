(* RRBA7_3552.v — 5 machine-checked BB(7) RRBA proofs (shard 3552) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3552_00 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RA1RD_1LE0LC_1RF0LD_---0RA_0LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3552_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1LF0LB_0RC0LE_1RC0RB_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3552_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1LE0LD_1RB0LC_1RG1RF_1LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3552_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LC_1LE0RC_1LF0LE_1RB1LE_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3552_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1LD_0LE---_1RF0LD_0RB0RA_1RG0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
