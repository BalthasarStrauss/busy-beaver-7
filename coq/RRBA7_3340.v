(* RRBA7_3340.v — 5 machine-checked BB(7) RRBA proofs (shard 3340) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3340_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3340_01 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RF_1LE1RA_0LF1RG_1RC0LA_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3340_02 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA0RF_1LD1LG_1LD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3340_03 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1RC_1LE1LD_0RF0RA_---1RB_1RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3340_04 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LE0RD_1LB1LG_1RF0LD_1RA0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
