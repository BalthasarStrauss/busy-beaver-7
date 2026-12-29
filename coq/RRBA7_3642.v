(* RRBA7_3642.v — 5 machine-checked BB(7) RRBA proofs (shard 3642) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3642_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE1LG_0LC0LF_0LC0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3642_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LF---_1LA1RG_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3642_02 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD1RD_0RE0LC_0LF0RB_0LG---_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3642_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE0LB_1RC---_1RG0RB_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3642_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RF_0LD1LE_0LA0LE_1RB---_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
