(* RRBA7_2999.v — 5 machine-checked BB(7) RRBA proofs (shard 2999) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2999_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD---_0LE1LD_1RF1LD_1RG0RG_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2999_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LC_0LE0LG_1LF0RF_1RB---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2999_02 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LG_1RE1RD_0LF0RE_0LA---_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2999_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LC1RD_0RF0LE_0RB1LF_0LA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2999_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RF0LA_1LC0LG_0LB0RF_0RE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
