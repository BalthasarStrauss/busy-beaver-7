(* RRBA7_920.v — 5 machine-checked BB(7) RRBA proofs (shard 920) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_920_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RG_1RE1LD_1RF0RB_---1RE_0RG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_920_01 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LD_1RE1RF_1RG1RA_---1LE_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_920_02 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RD1LB_1RE1RF_1LC0RC_0RD1RA_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_920_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LB_1LA0RD_0RC1LF_1LD0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_920_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LE0LD_1RF1LD_1RA0RF_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
