(* RRBA7_559.v — 5 machine-checked BB(7) RRBA proofs (shard 559) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_559_00 : ~halts (TM_from_str "1RB0LB_1RC---_1RD0LE_1LE0RG_1RF0LE_1RG1LF_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_559_01 : ~halts (TM_from_str "1RB1LA_0LC0RD_0LD1RD_1RE0LA_1RF0RB_1LD1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_559_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RA_---1RA_0RF0RB_1LG0RE_0LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_559_03 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_1RG1RE_0RF0LD_1LB0RE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_559_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_1LE---_0LB1LF_0LG1RA_1LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
