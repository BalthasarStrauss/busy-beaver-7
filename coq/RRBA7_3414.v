(* RRBA7_3414.v — 5 machine-checked BB(7) RRBA proofs (shard 3414) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3414_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RB_0LE---_1RA1LF_0LG0RA_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3414_01 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LG1LA_---1RE_0RF0RE_1LG0LC_1LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3414_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RD1RC_1LE0RG_1LF0LE_1RB0LG_1LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3414_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RG_1LE1RB_1LF0RE_1LC1LE_0LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3414_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE0LD_0RF0LG_1RB1RC_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
