(* RRBA7_2998.v — 5 machine-checked BB(7) RRBA proofs (shard 2998) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2998_00 : ~halts (TM_from_str "1RB0RA_1LC1RD_---0LD_1RA0LE_1LD1LF_1RF0LG_0LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2998_01 : ~halts (TM_from_str "1RB0RB_1RC0LB_1LD0RF_1RA1LE_0RE0LC_0RA1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2998_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA0LF_1RA0RG_1LB0LA_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2998_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_---1LD_1LE1LD_0RF0LD_0RB1LA_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2998_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_1RD1LE_1LC1LF_1RC0RE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
