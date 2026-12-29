(* RRBA7_3557.v — 5 machine-checked BB(7) RRBA proofs (shard 3557) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3557_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD1RD_1RE1LD_1RF0RA_---0LC_0RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3557_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0RD_1LA0RC_0LB---_0LG0RA_0LE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3557_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA0LD_1LE0LD_1RE0LF_1LC0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3557_03 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD0LE_1LE0RC_0LF0LG_1LD1LG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3557_04 : ~halts (TM_from_str "1RB---_0LC0RG_0RD1RC_1RE0LF_1RF0RA_1LD0LF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
