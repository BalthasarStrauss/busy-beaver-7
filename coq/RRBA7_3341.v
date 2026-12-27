(* RRBA7_3341.v — 5 machine-checked BB(7) RRBA proofs (shard 3341) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3341_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LG_1LF0RF_1RB1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3341_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0RC_1RE0RA_1LA---_1LB1LA_1RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3341_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1RC_0LB0LF_0LC1LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3341_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LB_---0RD_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3341_04 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD0LG_0RE0LB_0RF1RF_1LD1RE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
