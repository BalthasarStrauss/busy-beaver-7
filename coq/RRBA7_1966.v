(* RRBA7_1966.v — 5 machine-checked BB(7) RRBA proofs (shard 1966) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1966_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA1LD_1RD0RA_0RG1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1966_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0LF1LE_1LF0LE_0RA0LA_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1966_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RG_1RA0RC_1LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1966_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_1LA0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1966_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0LG1RB_1LA0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
