(* RRBA7_2334.v — 5 machine-checked BB(7) RRBA proofs (shard 2334) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2334_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LF_1RE0RA_1LA0LC_1LC1RD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2334_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0RC0RD_0LE1LG_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2334_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1LD_0LE1LB_0RC0RA_---1RG_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2334_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LA_1LA1LE_1LG1LF_1LG---_1LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2334_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD---_1LE1LD_0RE1LA_1RD0RB_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
