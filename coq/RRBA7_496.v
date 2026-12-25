(* RRBA7_496.v — 5 machine-checked BB(7) RRBA proofs (shard 496) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_496_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD0LC_1RE0RB_1RD1RF_1LB---_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_496_01 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_496_02 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LD_1RE0RG_1RG0RF_1RA1RC_1LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_496_03 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0RB_1RE0LF_0RF1RD_1LG1LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_496_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE0LD_1RF1RC_0RE0RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
