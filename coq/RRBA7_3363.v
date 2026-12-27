(* RRBA7_3363.v — 5 machine-checked BB(7) RRBA proofs (shard 3363) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3363_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RD_0RB1RD_0LG0LF_1LD---_1RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3363_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0RB0LE_1RB1LA_1RG0LB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3363_02 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD0LC_0LE0LG_1LA0RA_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3363_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LC_1RE0LF_---0RA_0LG0RD_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3363_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1RE_---0LB_1RC0RF_0LC1RG_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
