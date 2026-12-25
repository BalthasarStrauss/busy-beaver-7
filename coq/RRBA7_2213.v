(* RRBA7_2213.v — 5 machine-checked BB(7) RRBA proofs (shard 2213) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2213_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RE_0RE1RB_1LF0LG_0LB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2213_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE---_1RA0RF_1RG1RE_0LG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2213_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0RE0RB_0LF0RE_1RA---_0LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2213_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE0LD_0RB1LA_1RF0LG_1LD0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2213_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LE_1LC1RF_1LA---_1LG0LA_1RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
