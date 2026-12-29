(* RRBA7_3479.v — 5 machine-checked BB(7) RRBA proofs (shard 3479) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3479_00 : ~halts (TM_from_str "1RB1RA_0LC0LA_1LA1LD_1LC0LE_0LG1RF_0RA---_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3479_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LC_0LE---_1RF1LE_1RA1RG_1LE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3479_02 : ~halts (TM_from_str "1RB---_1LC1RG_1LA0LD_1LE0RF_1LF0LC_1RG0RC_0RD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3479_03 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RA_1RC1LE_1LD0LF_1RG0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3479_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LC_0LE0LG_1LF0RG_1RE---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
