(* RRBA7_473.v — 5 machine-checked BB(7) RRBA proofs (shard 473) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_473_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1RE0LG_1LF0LF_0RB1LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_473_01 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RD0LB_0RF1RE_1RD0RD_0LA0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_473_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_1LC1LB_1RF0RE_1RG0RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_473_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RA0LD_1LB0RA_0RF0RD_1RG1RE_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_473_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1LA1LE_0LB0LD_---1RB_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
