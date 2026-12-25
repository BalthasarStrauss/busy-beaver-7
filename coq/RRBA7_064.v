(* RRBA7_064.v — 5 machine-checked BB(7) RRBA proofs (shard 64) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_064_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_1LF1LC_0RE---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_064_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RC1LA_0LE1LA_0LF0LG_1RC0LE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_064_02 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF1RA_---1LE_0RF1LA_1LG1RG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_064_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD0LB_1RE1LE_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_064_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RD0LB_1RC1LE_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
