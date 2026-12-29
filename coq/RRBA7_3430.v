(* RRBA7_3430.v — 5 machine-checked BB(7) RRBA proofs (shard 3430) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3430_00 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RB1LA_1LE0RA_1LF1LG_0LC0LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3430_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD0RA_1RF1LE_0LF0LD_1RB1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3430_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LE_1RE1RF_1LF---_1LC0RA_0RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3430_03 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD0RD_1LA1RE_0LF0LB_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3430_04 : ~halts (TM_from_str "1RB1RG_0LC1RF_---0RD_1RE1RB_1LF0RG_1RC0LG_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
