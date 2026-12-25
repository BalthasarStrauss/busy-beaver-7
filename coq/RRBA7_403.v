(* RRBA7_403.v — 5 machine-checked BB(7) RRBA proofs (shard 403) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_403_00 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RC_0LA1LE_1LG1LF_1RB0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_403_01 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_0RD0RE_1LE1LF_0LC---_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_403_02 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RB_0LD1RE_1LF0RG_---1LG_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_403_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0LG1LE_1LC0LF_1RA0LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_403_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LE_1LC1RF_1LA0LF_1LD0RF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
