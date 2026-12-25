(* RRBA7_902.v — 5 machine-checked BB(7) RRBA proofs (shard 902) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_902_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1LF_1RB1LE_1LG0LD_1LF0RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_902_01 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LE1LD_1RA1LB_0RF0LG_0LD---_0LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_902_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1LD_1LE1LG_0RF---_0RB0LB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_902_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_902_04 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LD0RE_---1LB_1RG1RF_1RA0RC_0LB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
