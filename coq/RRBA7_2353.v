(* RRBA7_2353.v — 5 machine-checked BB(7) RRBA proofs (shard 2353) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2353_00 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RB_0RB0LE_1RB1LA_1RG0LB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2353_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD---_0LE0LC_0RF1RC_1RG0LE_0LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2353_02 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD0RB_0LD1RE_1LA0RB_1LA1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2353_03 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1RE0LF_0RA1LE_1LC1RE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2353_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_1LE0LA_0RF0LG_0LB1LF_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
