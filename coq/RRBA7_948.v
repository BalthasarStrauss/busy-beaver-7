(* RRBA7_948.v — 5 machine-checked BB(7) RRBA proofs (shard 948) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_948_00 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1LD_1RE0RB_1LB1RF_1RG0RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_948_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_0LD1LA_1RF1LG_0LD0RE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_948_02 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RB_0LD1LE_0LF0LA_1RF0RG_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_948_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_1LE---_1LA1RF_1RB1LG_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_948_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_1LE0RD_1LA1RA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
