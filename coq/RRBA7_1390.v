(* RRBA7_1390.v — 5 machine-checked BB(7) RRBA proofs (shard 1390) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1390_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_1RF0LE_---0RC_1LG0LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1390_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RE_1LE1RD_0RG0LF_1RC0LE_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1390_02 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_0RE0RC_1LF0RG_0LA1LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1390_03 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RG0LE_0RG1RF_0RC---_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1390_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LE0LD_1LA1LE_1LF0LC_1LG0RF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
