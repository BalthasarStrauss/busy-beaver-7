(* RRBA7_3460.v — 5 machine-checked BB(7) RRBA proofs (shard 3460) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3460_00 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LE0RB_0LB---_0RF0RG_0RG1RG_0LA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3460_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1RC_1LE0RF_0LA0LE_0RD---_0LG0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3460_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_1LE1LD_0RA0LF_0LD1LA_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3460_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RG_1RA0LE_1RE1LC_1RD0RC_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3460_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB0RB_1RF0LE_1LA0LG_1RB1RC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
