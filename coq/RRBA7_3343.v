(* RRBA7_3343.v — 5 machine-checked BB(7) RRBA proofs (shard 3343) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3343_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_1LB1LE_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3343_01 : ~halts (TM_from_str "1RB1RA_0LC0LA_1LE1RD_0RB0LF_0RA1LC_---0LG_0LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3343_02 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_0LB1LE_0LF0LC_1RA---_1RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3343_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1LB0LE_1LF1LC_0RE0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3343_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LE---_0LB0LG_1RG0RB_0LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
