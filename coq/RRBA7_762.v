(* RRBA7_762.v — 5 machine-checked BB(7) RRBA proofs (shard 762) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_762_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0LD_0LE0LA_1RF0LC_0RB0RF_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_762_01 : ~halts (TM_from_str "1RB1LB_1LC1RC_0LD0RD_1LF0RE_0RD1RD_1LA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_762_02 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1RG_0RE1RB_1LF1RD_0LB0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_762_03 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LF_1RE1RA_1LF1LE_0LG0RE_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_762_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LC_---0RE_0LF0RA_1RA0LG_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
