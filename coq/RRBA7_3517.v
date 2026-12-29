(* RRBA7_3517.v — 5 machine-checked BB(7) RRBA proofs (shard 3517) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3517_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LE_1RE0RA_1LC0LF_1LC1LD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3517_01 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE1RA_0LF0RE_1RG0LA_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3517_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LC---_0RF0LG_1RG0RA_0RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3517_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD0LE_1RE---_1LF1RA_1LG1LB_0RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3517_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RG_0RD---_1RD0LB_0RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
