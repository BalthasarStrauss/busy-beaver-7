(* RRBA7_3488.v — 5 machine-checked BB(7) RRBA proofs (shard 3488) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3488_00 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0RD_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3488_01 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RG1RD_0LD0LE_---1LF_0LC1LC_0RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3488_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LF0RG_1LB1RE_1RF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3488_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RG_1LE1LD_0LF0LC_0RA---_1LG1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3488_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RE_1LE1LC_1RF0LD_1RD1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
