(* RRBA7_789.v — 5 machine-checked BB(7) RRBA proofs (shard 789) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_789_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LB1RD_1RE0RC_1LF0RG_1RB0LF_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_789_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1RD_---1LA_1LF0LF_0RB1LA_1RE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_789_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_0LB1LE_0LF0LD_1LA0LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_789_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_1RA0RF_------") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_789_04 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LB_1RA0RD_---1LF_1LG0LA_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
