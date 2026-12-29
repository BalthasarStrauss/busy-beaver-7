(* RRBA7_3564.v — 5 machine-checked BB(7) RRBA proofs (shard 3564) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3564_00 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE0RD_0LG1LB_0RA1LF_0LD0LE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3564_01 : ~halts (TM_from_str "1RB0RB_1RC0LE_0LD0RG_1LG1LE_1LF1RA_---1LD_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3564_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_0LB1LF_1RC---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3564_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE---_1LF1LE_1LG0LD_1LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3564_04 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD1LC_0RA1LB_1RC0RF_1RA1RE_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
