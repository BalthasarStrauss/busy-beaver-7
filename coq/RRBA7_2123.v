(* RRBA7_2123.v — 5 machine-checked BB(7) RRBA proofs (shard 2123) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2123_00 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1RC0RD_1RA0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2123_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LC_1RB1RE_1RA1RF_1LG0RD_1RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2123_02 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD0LC_1RB1RF_1RD0RB_1RG0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2123_03 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD0RA_1LE1LF_0LA0LD_1RG0RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2123_04 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
