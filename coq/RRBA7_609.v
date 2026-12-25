(* RRBA7_609.v — 5 machine-checked BB(7) RRBA proofs (shard 609) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_609_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD0LC_1RE1RD_0LA1RF_1RD---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_609_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RB0RF_1RE1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_609_02 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LC0LD_0RA1LE_1LD0LE_1RG1RB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_609_03 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LC_1RF0RA_1LF1RG_0LA0RC_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_609_04 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RF_0LE0LD_1RE0RC_1RG1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
