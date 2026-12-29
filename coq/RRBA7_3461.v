(* RRBA7_3461.v — 5 machine-checked BB(7) RRBA proofs (shard 3461) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3461_00 : ~halts (TM_from_str "1RB0LC_0RC0LA_0RD0LF_1RE0RC_1LC1RB_0LG---_0LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3461_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LF_1RF---_0RG0RD_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3461_02 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RG_1LE---_0RF0LF_0LG1LF_0RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3461_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_0LG0RF_0RC0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3461_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RE1LD_1LB0LA_1RA0LG_1LB0RG_1LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
