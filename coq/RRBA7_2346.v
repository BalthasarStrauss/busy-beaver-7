(* RRBA7_2346.v — 5 machine-checked BB(7) RRBA proofs (shard 2346) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2346_00 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LD0RC_0LE0LG_0RA1LF_0LA0RD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2346_01 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LA0RD_0RA0LE_1RF---_0RB0LC_1RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2346_02 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LE0LD_1LC1LD_1RF1RE_---1RG_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2346_03 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RF1LD_1RC1LE_1RG0LD_---1RE_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2346_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD0RC_1RE0LB_1LB1LF_---0LG_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
