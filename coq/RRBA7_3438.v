(* RRBA7_3438.v — 5 machine-checked BB(7) RRBA proofs (shard 3438) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3438_00 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD1RD_1RE0RA_1RG0LF_0LA1LF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3438_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA0RB_1LE1LC_---1RC_0LG1LE_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3438_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1LE1RE_1RD0LA_0RG0LE_0RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3438_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC0LA_1LA0LD_1RF0RB_0RA1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3438_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LF1LD_1RA0LD_1RC0RF_0RG0RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
