(* RRBA7_2130.v — 5 machine-checked BB(7) RRBA proofs (shard 2130) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2130_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1LA_0RF0RB_0LC0LF_0LG0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2130_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA1LG_0RG0LF_0LC0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2130_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LG_0LF0RB_0LC1RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2130_03 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RE_0LC1LC_1LF1RG_0LA0LD_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2130_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD0RB_0LD1RE_1LF1LE_0LG1LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
