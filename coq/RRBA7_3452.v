(* RRBA7_3452.v — 5 machine-checked BB(7) RRBA proofs (shard 3452) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3452_00 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_1LE1RG_1LF0LE_0LB0RE_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3452_01 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD0RC_0LE1RA_0RC1RF_1LB---_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3452_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LG0LD_0LE1LG_0RF0LB_1LB1RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3452_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA1LB_0RA1RB_1LE0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3452_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LG_1LF0RA_1RE---_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
