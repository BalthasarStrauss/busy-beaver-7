(* RRBA7_3454.v — 5 machine-checked BB(7) RRBA proofs (shard 3454) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3454_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LB_1LE1LC_0RF---_1RA1RF_0LB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3454_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE0RF_0LF0LB_0LC1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3454_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LD_0RE0RF_1RA1LB_0RB0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3454_03 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD1LA_0RB0RE_1RC1RF_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3454_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB0LD_1RE0RD_1LF0LA_---1LG_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
