(* RRBA7_1391.v — 5 machine-checked BB(7) RRBA proofs (shard 1391) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1391_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD1LC_1LA1RE_1RD0RD_1RA0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1391_01 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_0RE0LD_1LA0RF_1LA1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1391_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RF0LG_1LD0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1391_03 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1RE1RG_1LF0RA_0RB0LF_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1391_04 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LC0LC_1LF0RG_0LA0LD_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
