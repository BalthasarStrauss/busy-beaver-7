(* RRBA7_2997.v — 5 machine-checked BB(7) RRBA proofs (shard 2997) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2997_00 : ~halts (TM_from_str "1RB0LF_1LC1LG_---0LD_0RE1LF_1RE1RA_1RA0RA_0LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2997_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RF_1LE1RA_0LA1RF_0RD0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2997_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RG_1LE---_1LA1LF_1RA0LD_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2997_03 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD1RG_1LE0RF_1LF0LE_1RA1LD_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2997_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LF_0RC0RG_1LC1LF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
