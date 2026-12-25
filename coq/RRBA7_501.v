(* RRBA7_501.v — 5 machine-checked BB(7) RRBA proofs (shard 501) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_501_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RF_1RB0RB_0RE1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_501_01 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_0RE0LD_0LF0RG_0RG---_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_501_02 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0RB_0LD0LE_1RA1LE_1RE0RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_501_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0LG_0LB0LA_1RB1LF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_501_04 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
