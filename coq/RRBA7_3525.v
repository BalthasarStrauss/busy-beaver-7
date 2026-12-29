(* RRBA7_3525.v — 5 machine-checked BB(7) RRBA proofs (shard 3525) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3525_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RC1LD_1LE0LE_1LF0LE_0RF0RA_1RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3525_01 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD1RA_0LG1RE_1LF1LC_1RC0LE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3525_02 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RE_1RG1RE_0LE1LF_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3525_03 : ~halts (TM_from_str "1RB0RE_0LC0LC_0RG1LD_1LE1LA_0RF1RC_1RA1RF_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3525_04 : ~halts (TM_from_str "1RB1RB_1LC1RA_1RD0LC_0RE1RA_0LB1RF_0RG---_0RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
