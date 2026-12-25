(* RRBA7_678.v — 5 machine-checked BB(7) RRBA proofs (shard 678) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_678_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0LG0RD_1LC0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_678_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RC_1LE0LD_0LF1LE_1RF0RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_678_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_0LG---_1RG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_678_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LC1LD_1RE1LD_1RA1RF_0RB0RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_678_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LG_---1LE_0RF0LB_0LE0RG_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
