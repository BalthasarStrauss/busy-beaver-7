(* RRBA7_2955.v — 5 machine-checked BB(7) RRBA proofs (shard 2955) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2955_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RC_0RE0RA_1LA---_1RF1LG_1LB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2955_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD1LG_0RE0LF_1LF0RB_1LC0LA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2955_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD1LG_1LF1LE_0RE0LD_0RG0LC_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2955_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LF0LA_1LA1RG_0RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2955_04 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD1LC_1RE1LD_1RF0RA_---1RE_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
