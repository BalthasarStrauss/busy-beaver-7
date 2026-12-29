(* RRBA7_3443.v — 5 machine-checked BB(7) RRBA proofs (shard 3443) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3443_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LD0LC_1RE0RG_1RA0RF_1LA---_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3443_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_1LB1LE_0RA0LC_0LE0LG_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3443_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RG_0LE---_1RA1LE_1RC1LD_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3443_03 : ~halts (TM_from_str "1RB1RA_0LC0LF_1LE0LD_1LC1RE_0RA1LE_---1LG_0LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3443_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RF_1LE1RE_1RD0LA_0RG---_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
