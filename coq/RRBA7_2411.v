(* RRBA7_2411.v — 5 machine-checked BB(7) RRBA proofs (shard 2411) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2411_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LE_1LE1RA_0RE1LF_0LG1RC_1RG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2411_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LC_0RD1RA_0RF1RG_1LC0RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2411_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LB1RD_1LE0RA_1LA0LF_0LE---_0LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2411_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_0LA0LG_1LF0LC_0RE1LE_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2411_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD---_1LE1RD_1LB1LG_1LC0RF_1RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
