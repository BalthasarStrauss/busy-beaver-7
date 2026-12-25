(* RRBA7_007.v — 5 machine-checked BB(7) RRBA proofs (shard 7) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_007_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LC0LD_1LE1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_007_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RA0LD_0LB0LG_1LF0RC_0RA1LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_007_02 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LG1LD_0LE0RB_1LA0LB_1RC1RF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_007_03 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RC_1LE1RD_0RF0LA_---0RG_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_007_04 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1LE_0LA0LB_1RF0LD_---0RG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
