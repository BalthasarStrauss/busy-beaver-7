(* RRBA7_634.v — 5 machine-checked BB(7) RRBA proofs (shard 634) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_634_00 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD---_1LE1LD_1RA0LA_0RG1RE_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_634_01 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LA0LD_1RE0LG_1RF---_0RC0RA_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_634_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA1LF_0LC0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_634_03 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_634_04 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA1LA_1RG1LB_1RF0RE_0RD1RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
