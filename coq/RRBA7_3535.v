(* RRBA7_3535.v — 5 machine-checked BB(7) RRBA proofs (shard 3535) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3535_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LF1RB_0RE1RD_0RB1LC_1LG0LA_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3535_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA1LG_1RA0RE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3535_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB1LD_1LA0LD_1RA0RB_0LG0LB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3535_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LC_1LE1RD_0RA1RE_0LA1LG_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3535_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LE_1LC1LG_1RC0RB_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
