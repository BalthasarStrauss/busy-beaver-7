(* RRBA7_3470.v — 5 machine-checked BB(7) RRBA proofs (shard 3470) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3470_00 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RF_1RA1LE_1RF0LE_1LD0RG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3470_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LC0LD_1LE1LD_1LF0RB_1LA0LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3470_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LF0LD_1RA0LC_1RD---_0RB0RG_1RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3470_03 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD1LE_0LA1LD_---0RF_1RA0RG_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3470_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_1RA1LE_1LC0LB_1LC0RG_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
