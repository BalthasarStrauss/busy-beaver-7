(* RRBA7_1696.v — 5 machine-checked BB(7) RRBA proofs (shard 1696) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1696_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LA0LG_1RA0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1696_01 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RA1LC_1RG1RE_1LF0RA_1RC0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1696_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RG_0LE0LD_1RF0RC_1RE1RA_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1696_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1LF1LE_1LB0LD_1LA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1696_04 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LG0LD_1RE1LA_0RE1RF_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
