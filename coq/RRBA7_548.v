(* RRBA7_548.v — 5 machine-checked BB(7) RRBA proofs (shard 548) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_548_00 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_548_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1LD_0LE---_1RA1LE_1LC0RG_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_548_02 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LC_1RE0RF_1LB0LE_1RC1RG_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_548_03 : ~halts (TM_from_str "1RB1LC_0LC0LG_1LE0LD_1LB1RF_1RF0RE_1LG1RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_548_04 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RB_1RE0LE_0RA0LF_0LG---_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
