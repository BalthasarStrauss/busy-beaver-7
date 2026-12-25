(* RRBA7_856.v — 5 machine-checked BB(7) RRBA proofs (shard 856) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_856_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE---_0LG0RF_0LB0RC_1RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_856_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RC1LD_1LA0LE_0RA1LF_0LA0RE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_856_02 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1LE0LF_0RA1LE_1LC1RE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_856_03 : ~halts (TM_from_str "1RB1LC_1LA1LA_0LD0RD_1RE0LA_0RF0RE_0RB1RG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_856_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RE_1LB0LA_1LF1RG_0RG1RA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
