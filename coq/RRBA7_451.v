(* RRBA7_451.v — 5 machine-checked BB(7) RRBA proofs (shard 451) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_451_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RG_1RA0RF_1RD1RE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_451_01 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD0LC_1RE1RD_0LA1RF_0LG---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_451_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_0RG---_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_451_03 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RA_1LB1LF_0LE0LD_0LB0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_451_04 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LG1RD_0RA0LE_1RA1LF_1LE0LC_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
