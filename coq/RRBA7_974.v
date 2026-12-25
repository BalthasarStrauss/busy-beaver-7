(* RRBA7_974.v — 5 machine-checked BB(7) RRBA proofs (shard 974) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_974_00 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD1RG_1RE1LD_1LA1RF_1RD0RE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_974_01 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1LE0RC_0RG1RF_---1RG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_974_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA0RG_1RA0RC_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_974_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RE_1RF0RD_1RB0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_974_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD0LC_1RE0RB_1RD0RF_1LE---_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
