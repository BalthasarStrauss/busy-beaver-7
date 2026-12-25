(* RRBA7_079.v — 5 machine-checked BB(7) RRBA proofs (shard 79) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_079_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LF_0LC1LA_1LF0LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_079_01 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA0RD_0RA1RC_1LF---_1LB1LG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_079_02 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LC0LD_1RE1LD_1RF0RA_0RE0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_079_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RG0LG_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_079_04 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LA1LD_1RB1LE_1LF0LC_1RF0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
