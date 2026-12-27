(* RRBA7_2993.v — 5 machine-checked BB(7) RRBA proofs (shard 2993) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2993_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1LE_0LA1LG_0RF---_0RG1RF_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2993_01 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RF0LD_1LE0LD_0LB0LG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2993_02 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RB0LC_1LF0RE_1RA---_1LE1LG_0RG0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2993_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD---_1LE1LG_1LG0LF_1LE0LE_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2993_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RD_1LE1LG_1LF0LB_0RF0RA_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
