(* RRBA7_3432.v — 5 machine-checked BB(7) RRBA proofs (shard 3432) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3432_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LB_1LC0LD_0RE0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3432_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1LE0LD_1LF0RA_0LA0RF_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3432_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LG---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3432_03 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LG1LD_0LE0LF_1RF---_1RG1LC_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3432_04 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RB_1RE1LG_1LF0RG_---0LD_1LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
