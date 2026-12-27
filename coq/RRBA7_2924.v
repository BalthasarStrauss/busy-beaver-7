(* RRBA7_2924.v — 5 machine-checked BB(7) RRBA proofs (shard 2924) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2924_00 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD0RB_1LB1RE_1LF0RG_0LA1LF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2924_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1RE0RA_1LC0LE_1LG---_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2924_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_0LE0RD_1RC0LC_0RG1RE_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2924_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_1LA1RB_0RC0LA_---0RG_0RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2924_04 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1LD_1RC0RB_1LB1LG_1RA0RF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
