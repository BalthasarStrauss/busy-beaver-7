(* RRBA7_160.v — 5 machine-checked BB(7) RRBA proofs (shard 160) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_160_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_1LE1LF_1RC---_0RG0LG_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_160_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1RE1LB_0RA0RE_1RD0LA_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_160_02 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1LA_1RA0LE_1RA1LD_0RE0RB_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_160_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LB0LB_0RF0RD_1LD0RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_160_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LG0LA_1LA0LF_1RG1RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
