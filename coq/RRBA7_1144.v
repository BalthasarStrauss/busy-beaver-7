(* RRBA7_1144.v — 5 machine-checked BB(7) RRBA proofs (shard 1144) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1144_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RG_1LE0RB_0RA0LA_0LE1RD_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1144_01 : ~halts (TM_from_str "1RB0RA_1LB1RC_0LD1RD_1LE1LB_1RA1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1144_02 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LF_1LE1RD_1RG1LC_0LB1LC_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1144_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD1LD_1LA0LC_1RF0LD_---0RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1144_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RB_0LE1LE_1RG1LF_1LE0LF_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
