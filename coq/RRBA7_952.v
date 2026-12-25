(* RRBA7_952.v — 5 machine-checked BB(7) RRBA proofs (shard 952) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_952_00 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LB1RE_0LC1LC_1RF0RC_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_952_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC1LG_1LF0LA_1LA0LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_952_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LD0LE_1RA1RC_1RE0RG_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_952_03 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LG0LD_1RE1LA_0RE1RF_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_952_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA0LG_1LE0LA_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
