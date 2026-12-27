(* RRBA7_2313.v — 5 machine-checked BB(7) RRBA proofs (shard 2313) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2313_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1RG_0LB1LF_0RD0RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2313_01 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RA_1LE1LD_1RF1LG_---1LA_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2313_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_1LA0RF_0RD0LB_1RA---_1RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2313_03 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RE0RD_0LB0LF_1RD1LG_---0RC_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2313_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0RA_0LE0RB_1LF0RD_0LB0LE_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
