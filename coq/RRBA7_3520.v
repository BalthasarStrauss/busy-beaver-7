(* RRBA7_3520.v — 5 machine-checked BB(7) RRBA proofs (shard 3520) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3520_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_0RA1LE_0LA1RF_1RA1RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3520_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LB_0RE1RB_1RF0RA_0RA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3520_02 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RB1LD_1LE0LD_1LF0LG_0RG---_1LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3520_03 : ~halts (TM_from_str "1RB0LA_0RC1RA_1LD0RB_1RE---_1LF0RF_0LD0LG_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3520_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LD_1RF0LE_1LA0LE_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
