(* RRBA7_3423.v — 5 machine-checked BB(7) RRBA proofs (shard 3423) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3423_00 : ~halts (TM_from_str "1RB1RD_0LB1LC_1LD1RG_0RE0LE_0LG0LF_1RG---_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3423_01 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RD1LC_1RA0LE_0RB1RE_0LG0LF_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3423_02 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RD0LC_0RE1RE_1LF1RA_0LA1LB_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3423_03 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1LC_0RB0RF_1RD1LB_0RG1RA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3423_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD0LC_0LE0RG_1RA0RF_1LB0RD_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
