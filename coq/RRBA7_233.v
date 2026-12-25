(* RRBA7_233.v — 5 machine-checked BB(7) RRBA proofs (shard 233) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_233_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LG_1RE1LD_1LF1RA_1LC0LF_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_233_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_0RF0LA_1RF1RB_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_233_02 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_1LE0RD_1RF0LG_0RC1RF_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_233_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LD1RE_1LB0LD_1RA1RF_0RG0RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_233_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LF_0RE1LD_0RB1RE_1LA0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
