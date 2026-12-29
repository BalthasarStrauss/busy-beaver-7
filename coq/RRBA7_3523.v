(* RRBA7_3523.v — 5 machine-checked BB(7) RRBA proofs (shard 3523) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3523_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LC_1RE1RD_1LF1RA_1RG0RF_1LC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3523_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_1LA0RF_0LG0RC_0LB0LA_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3523_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0LF0RF_0RB1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3523_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RE0RD_1LF0RD_1LD0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3523_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD1RA_1LF1LA_1LC1LG_1RC---_0LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
