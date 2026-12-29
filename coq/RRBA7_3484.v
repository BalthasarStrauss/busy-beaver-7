(* RRBA7_3484.v — 5 machine-checked BB(7) RRBA proofs (shard 3484) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3484_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD---_1RE1RF_0LA1LD_0RG1LB_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3484_01 : ~halts (TM_from_str "1RB1RF_0RC1LD_1RD0RA_1LE1RG_1LB0LE_---1RC_1RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3484_02 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RB1LD_1LE0LF_1LC0LG_1LE---_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3484_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LA_0LE1LA_0RB1LF_0LG0RD_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3484_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LE_0LE0LA_1RB1LF_1RD1RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
