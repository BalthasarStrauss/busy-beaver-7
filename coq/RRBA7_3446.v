(* RRBA7_3446.v — 5 machine-checked BB(7) RRBA proofs (shard 3446) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3446_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_---1LD_0RE0LD_1RA0RF_0LE1RE_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3446_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD1RC_1LE0RD_1LB0LF_---0LA_0LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3446_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RF_0RD1LE_0LA0RA_1RG0LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3446_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LB_0RF0LD_1LD0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3446_04 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RE1LD_0LA1LF_0LD0RB_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
