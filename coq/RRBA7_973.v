(* RRBA7_973.v — 5 machine-checked BB(7) RRBA proofs (shard 973) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_973_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_973_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC1LG_1LF0LA_1LA0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_973_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RA_1RE0RE_1LF1RB_1LG0LF_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_973_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RE0LD_1RF1RG_1RA0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_973_04 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LA1LD_1LE---_1RF0LE_1LA1RF_1LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
