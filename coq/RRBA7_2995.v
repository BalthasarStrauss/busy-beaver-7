(* RRBA7_2995.v — 5 machine-checked BB(7) RRBA proofs (shard 2995) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2995_00 : ~halts (TM_from_str "1RB---_0LC1RG_1LE0RD_0RB1RF_1RD0LE_1RC0RB_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2995_01 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RG_1LE0LD_1RF1LD_1RA0RF_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2995_02 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB1LD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2995_03 : ~halts (TM_from_str "1RB0LA_1LC0RB_0RF0LD_0LE0RA_0LC1LC_1RF0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2995_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0RD_0RG---_0LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
