(* RRBA7_2915.v — 5 machine-checked BB(7) RRBA proofs (shard 2915) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2915_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RC_0RE1LF_1RF0RA_0LA0LA_0LF1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2915_01 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RA0LD_0LE1LC_1LC1LF_---0LG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2915_02 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD---_1RE1LE_0RA1LE_1RG0LB_1RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2915_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LA_1LE1LF_1RB1LF_1RA0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2915_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_1RB0LA_1RF0LB_---0RG_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
