(* RRBA7_962.v — 5 machine-checked BB(7) RRBA proofs (shard 962) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_962_00 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RC1RE_0RC0RF_0RG0RD_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_962_01 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RA1RD_1LE---_0LC0LF_0LD0RF_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_962_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LE0LD_1RA1LD_1RG0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_962_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG0LD_1LA1LF_1RF---_0RA0RC_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_962_04 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RE0LD_1LA1LF_1RB1RB_0LC1LG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
