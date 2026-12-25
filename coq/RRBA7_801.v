(* RRBA7_801.v — 5 machine-checked BB(7) RRBA proofs (shard 801) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_801_00 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0RG0LE_---1LF_1LB1RD_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_801_01 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_801_02 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RG1LD_1RE0RF_0LD0LA_1LG---_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_801_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1RG1RB_1LC---_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_801_04 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RE_1LE1RA_1RF0LE_1LG1RG_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
