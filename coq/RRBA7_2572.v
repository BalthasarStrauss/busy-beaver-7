(* RRBA7_2572.v — 5 machine-checked BB(7) RRBA proofs (shard 2572) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2572_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1LD_0LB1RF_0RG---_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2572_01 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD1RG_1RE1LD_1LF0RD_1LA0LF_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2572_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RF_---0RD_1LA0LG_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2572_03 : ~halts (TM_from_str "1RB0LA_1LC1LC_1RD0LB_1LA1RE_1LD1RF_1RD0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2572_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LB_0LG0RF_---0RE_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
