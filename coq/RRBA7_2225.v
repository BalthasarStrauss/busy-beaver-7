(* RRBA7_2225.v — 5 machine-checked BB(7) RRBA proofs (shard 2225) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2225_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF1RD_1RE1LD_1RC1RA_1LD0LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2225_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0LG---_1RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2225_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LE1RE_1LF0LG_0RB0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2225_03 : ~halts (TM_from_str "1RB---_1LC0LB_0LA1LD_1LE1RD_1RF0LD_1RG0RF_1LB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2225_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LA_0RB1LA_1LF0LD_0LB1LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
