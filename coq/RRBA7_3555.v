(* RRBA7_3555.v — 5 machine-checked BB(7) RRBA proofs (shard 3555) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3555_00 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD---_1LB0LF_1RD0LE_0RF1RG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3555_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LG1LD_1LE0LD_0RE0LF_1LC---_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3555_02 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0LC1RA_0LA0LC_0LF0RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3555_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RA0LD_0RB1LB_1RF1LG_1RC0RG_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3555_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0RD_1RF0LE_1LD0LG_0RE1RA_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
