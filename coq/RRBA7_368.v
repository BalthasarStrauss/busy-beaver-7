(* RRBA7_368.v — 5 machine-checked BB(7) RRBA proofs (shard 368) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_368_00 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LG_0RG1LE_1RG0LF_1LG---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_368_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1RB_0LE1RE_1LF---_0RC0LG_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_368_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RC_1LF1LE_0LA0LD_0RA---_1RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_368_03 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD1RE_1RC1RB_1RF0RC_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_368_04 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1LE0LF_0RA0RC_1LC1RE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
