(* RRBA7_2351.v — 5 machine-checked BB(7) RRBA proofs (shard 2351) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2351_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0RD_1LB1LC_0LA1RG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2351_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RA_0RF0RE_1LF---_0LG0LF_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2351_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_---0LD_0RE0LD_0RF1RF_1LG1RA_0LA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2351_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LD0LB_0RE0LD_1RB1RG_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2351_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LF_1RB1LF_1RA0LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
