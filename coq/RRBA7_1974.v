(* RRBA7_1974.v — 5 machine-checked BB(7) RRBA proofs (shard 1974) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1974_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LF_1LE0RA_0LG0LA_0RB1RC_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1974_01 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RF1LD_1LE0LC_1LC0LG_1LA0RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1974_02 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA1LE_0RA0RF_0RG---_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1974_03 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_1LE1LA_0RF0RF_0RD1RG_1LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1974_04 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD1LG_1RG1LE_1RD0LF_0LC---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
