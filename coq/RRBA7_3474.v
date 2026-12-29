(* RRBA7_3474.v — 5 machine-checked BB(7) RRBA proofs (shard 3474) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3474_00 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RA_1RG1LE_1RF0LB_1LD1RD_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3474_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LC1RD_0RA0LB_1LF0RD_0LG1RD_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3474_02 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RC_1LA0LE_0LA0LF_0RD1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3474_03 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD0LC_1LA1RF_1LB---_0RG0RF_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3474_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0LD_0RE1LG_1RF1LB_1LB1RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
