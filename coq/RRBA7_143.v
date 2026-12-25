(* RRBA7_143.v — 5 machine-checked BB(7) RRBA proofs (shard 143) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_143_00 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD---_1LE1RA_0RA0LF_1RG0LG_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_143_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE0RB_0RB1LA_1RF0LG_1LD0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_143_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RD0RB_1RA0RF_0RG1RE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_143_03 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB0RB_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_143_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_0LF0LA_1LE0RD_1RG---_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
