(* RRBA7_2340.v — 5 machine-checked BB(7) RRBA proofs (shard 2340) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2340_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1LA_1LE0RF_1RE0LC_0LG1LC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2340_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB1LD_0RF0RG_1RD0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2340_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RB_0RB0LE_1LA1LB_0LD0RF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2340_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RF0LD_1LE0LA_1LC0RB_---1RE_0RF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2340_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LC0LD_0LF0LE_0LB0LC_0RG0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
