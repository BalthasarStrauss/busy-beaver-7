(* RRBA7_2923.v — 5 machine-checked BB(7) RRBA proofs (shard 2923) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2923_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LD0LB_0RE0LF_1RF0RA_0RA1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2923_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RE1LD_1LE0RG_1RF0LG_1LE1RC_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2923_02 : ~halts (TM_from_str "1RB---_1LC1LE_1LE0LD_1LC0LC_0RE0RF_1RG1RF_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2923_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_0RC1RF_---1LD_1RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2923_04 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1LD_0LB1RF_0RG---_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
