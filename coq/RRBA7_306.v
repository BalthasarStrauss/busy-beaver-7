(* RRBA7_306.v — 5 machine-checked BB(7) RRBA proofs (shard 306) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_306_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LA0LD_1LC1LB_0RB0RF_0RG1LF_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_306_01 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RD1LB_1RE1RG_1RB0RC_---1LC_0RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_306_02 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RF_0LE1LC_0RA1LC_0RG0RE_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_306_03 : ~halts (TM_from_str "1RB1RE_1LB1RC_0LD1RD_1LE0RF_1RF0LC_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_306_04 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD1LF_1RE1RB_1LF0RC_1RA0LF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
