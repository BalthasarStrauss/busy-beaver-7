(* RRBA7_3448.v — 5 machine-checked BB(7) RRBA proofs (shard 3448) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3448_00 : ~halts (TM_from_str "1RB0RB_0LB0RC_1RD---_0LE0RF_1RA1LD_1RG0LD_1LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3448_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1RD_1LE0LA_0RB1RD_1RG---_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3448_02 : ~halts (TM_from_str "1RB1RF_0RC1RA_0RD1LA_1LE1RF_0LD0LA_0LE0RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3448_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RG0LD_1LA1LC_0RF1RB_0RB---_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3448_04 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LG0LD_1LE0RE_0RB0LB_1RA0RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
