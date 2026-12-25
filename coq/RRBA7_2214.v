(* RRBA7_2214.v — 5 machine-checked BB(7) RRBA proofs (shard 2214) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2214_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RF0LD_0LE0LC_1RC1RB_1RA0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2214_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD---_1LE0RA_1RF0RF_0LB1RG_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2214_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LA0LF_0RB0RG_0LA1LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2214_03 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2214_04 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LB1LD_1RE0LA_1LB0RA_1RA1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
