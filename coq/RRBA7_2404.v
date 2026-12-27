(* RRBA7_2404.v — 5 machine-checked BB(7) RRBA proofs (shard 2404) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2404_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_1LE1RB_1RC0LB_1LC1RA_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2404_01 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD---_1RE0RC_1LF1RA_0RE0LG_1LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2404_02 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD---_0LE1RG_0LF1RE_0RB1LD_0RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2404_03 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RF_1LE0RF_0LB0LD_1RG0RA_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2404_04 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0LE_0LA1LD_---0RA_1RA0RG_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
