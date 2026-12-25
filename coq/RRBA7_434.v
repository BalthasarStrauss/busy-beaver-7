(* RRBA7_434.v — 5 machine-checked BB(7) RRBA proofs (shard 434) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_434_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0RC1RC_0LG0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_434_01 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LC0RD_1RB0LE_0LF0RG_1LG---_0LA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_434_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RA_1LE1RG_1LF0LE_1RD1LF_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_434_03 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD0LC_0RE0RB_1RF---_0RC1LG_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_434_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD1RB_0RC0LE_1LA1RD_0LD1LG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
