(* RRBA7_322.v — 5 machine-checked BB(7) RRBA proofs (shard 322) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_322_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LE_0LG0RF_---0RE_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_322_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA1LF_0RF0RG_1RA0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_322_02 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RB_1RE0LD_1LF1RA_1RC1LF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_322_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_1LE1LA_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_322_04 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LF1RD_1RE1LA_0RE1RF_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
