(* RRBA7_3334.v — 5 machine-checked BB(7) RRBA proofs (shard 3334) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3334_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1RE0LF_0LD---_1LA1LC_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3334_01 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0LC_1RB0LC_1RF0RB_0RD1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3334_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RG_1RE0LA_1LD0LD_0RE0RB_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3334_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LC_1RE---_0RB1RF_1LA0RD_0LE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3334_04 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LD0RF_1LE1RB_1RF0LE_0LA0RG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
