(* RRBA7_739.v — 5 machine-checked BB(7) RRBA proofs (shard 739) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_739_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LB_1LC1RF_0RB---_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_739_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1RG---_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_739_02 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LD0LC_1LE0LG_0RF1RB_0LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_739_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA0RG_0RC1RE_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_739_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RG_1LE0LD_1RE1LF_0RF1LB_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
