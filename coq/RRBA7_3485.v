(* RRBA7_3485.v — 5 machine-checked BB(7) RRBA proofs (shard 3485) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3485_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RE_0LA0RG_1RA0LB_0LG---_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3485_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RB_0LE0RG_1LF---_1LB1LA_0LF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3485_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LG_1LC0LD_0RE0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3485_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LG0LD_1RE1LE_1LF---_1LC0LE_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3485_04 : ~halts (TM_from_str "1RB0RG_0LC0LB_1LD1LC_1RE1RB_1RF0RE_1LF0LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
