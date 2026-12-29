(* RRBA7_3498.v — 5 machine-checked BB(7) RRBA proofs (shard 3498) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3498_00 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD1RA_1LA---_1LF0LE_1LA1LG_0RG0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3498_01 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RA_1LE0LD_1LA0LG_---1RC_0LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3498_02 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD1RE_0LF1LA_1RD0RF_1RG0RC_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3498_03 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LC_1LE0RA_1LF0LF_1RA1RG_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3498_04 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LC1LD_0LE1LC_1RF0LA_0RB---_0RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
