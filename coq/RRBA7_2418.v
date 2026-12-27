(* RRBA7_2418.v — 5 machine-checked BB(7) RRBA proofs (shard 2418) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2418_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LA_1LE1LG_1RB1LF_1RA---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2418_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE1LG_1LF1RE_1RA1RD_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2418_02 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1RD_0RE0LF_1LF1RG_0LA0RA_1RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2418_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1LE1LA_1LB1LG_0LB1RF_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2418_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LE0RA_1LA0LF_1RE0LC_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
