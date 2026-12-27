(* RRBA7_2323.v — 5 machine-checked BB(7) RRBA proofs (shard 2323) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2323_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LA_1LA0RA_1RB0RG_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2323_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD1LD_0LE0RF_1LA1LB_1RG1RE_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2323_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG0LD_1LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2323_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LF_---0LC_1RB1RA_1RA0LG_1LE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2323_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD---_0RG1RE_1LF1RC_1RG0LD_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
