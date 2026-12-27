(* RRBA7_2983.v — 5 machine-checked BB(7) RRBA proofs (shard 2983) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2983_00 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE1RA_0LF0RE_1RC0LA_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2983_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF0LD_0LE1LG_1RF---_0RG1RA_1LE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2983_02 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RF1LA_1RA0LE_0LD0LG_0RA---_1LC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2983_03 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RD_1LB0LE_0LC0RF_1RG0LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2983_04 : ~halts (TM_from_str "1RB0RD_1LC---_1RA0RD_1RC0LE_1LD1LF_1LG0LD_1RG0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
