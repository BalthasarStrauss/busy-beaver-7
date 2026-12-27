(* RRBA7_2920.v — 5 machine-checked BB(7) RRBA proofs (shard 2920) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2920_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RG0LD_1RE---_0LF0RG_1RB0LB_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2920_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RA_1RB1LB_0RF0LC_0RB0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2920_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0RD_0RB1LA_1LF---_0LG0RA_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2920_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RG0LD_0LE---_0LF1LC_1LB0LC_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2920_04 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LE_1RE0RA_1LF0LE_0RA0LE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
