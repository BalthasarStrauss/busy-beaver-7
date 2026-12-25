(* RRBA7_579.v — 5 machine-checked BB(7) RRBA proofs (shard 579) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_579_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_0LE0LD_1RE0RB_1RG1RE_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_579_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RE_0RG1LF_1RA0LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_579_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LG0LA_1RG0RF_0LA0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_579_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LD_0RG1RB_0LC1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_579_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RC_0RF0LE_1LF0LB_0RB0LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
