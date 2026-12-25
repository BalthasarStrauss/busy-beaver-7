(* RRBA7_2238.v — 5 machine-checked BB(7) RRBA proofs (shard 2238) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2238_00 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1RC_1LE1RB_1RD0LF_0LB1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2238_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF0LA_1LE---_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2238_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RF_1LE1LC_0LA1LE_---1RG_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2238_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RF_1RE1LA_---0LF_0RD1LF_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2238_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC1LB_1RA0LD_0RC0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
