(* RRBA7_788.v — 5 machine-checked BB(7) RRBA proofs (shard 788) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_788_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RA_0LF0LE_0RC0LE_1RE1LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_788_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1RE1LE_1LF0RF_1LA1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_788_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE0LG_0LA1LC_1LC1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_788_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD0LC_1RE1LD_1RF1RG_1RC---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_788_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RE0RG_0LB0RF_1LC1RD_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
