(* RRBA7_806.v — 5 machine-checked BB(7) RRBA proofs (shard 806) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_806_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE---_1LF1LE_0RB0RG_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_806_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LG0RD_1LC---_1LG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_806_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RC1LD_0RB0LA_1RF0LF_1RB1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_806_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB0LD_1LE---_0LB1LF_0LG1RA_1LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_806_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1RB0LD_1LB1RA_0RE1RG_1RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
