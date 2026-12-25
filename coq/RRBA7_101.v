(* RRBA7_101.v — 5 machine-checked BB(7) RRBA proofs (shard 101) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_101_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1RC_1LF1LE_0RB0LD_1RB1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_101_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LE0LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_101_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0LD_0RE0LB_0RB1LB_1LD1RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_101_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0LE0RB_1RF---_1RC1RE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_101_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF0LD_0LE1LE_0LB---_1LB0RG_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
