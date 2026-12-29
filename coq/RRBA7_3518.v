(* RRBA7_3518.v — 5 machine-checked BB(7) RRBA proofs (shard 3518) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3518_00 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RE_0RC1LC_1RF1LA_0LG0RD_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3518_01 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LE_1RA1RE_1LC1LF_1RB0RD_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3518_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RG0LA_1RF0LG_---0RD_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3518_03 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RC_0RA1LE_1LC1LF_0RD1LA_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3518_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RG_1LE1LA_1RF0LE_0RC1RA_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
