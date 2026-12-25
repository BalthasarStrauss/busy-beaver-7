(* RRBA7_1964.v — 5 machine-checked BB(7) RRBA proofs (shard 1964) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1964_00 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RC_0LA1LE_0LG1LF_1RB0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1964_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1964_02 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RD_1LE---_1LF0LE_0RA0LG_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1964_03 : ~halts (TM_from_str "1RB0RC_1LC1LB_0RD0LC_1RE1RG_1RF1RE_1RA1LF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1964_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE1RB_1LF1RD_0LB0LG_1RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
