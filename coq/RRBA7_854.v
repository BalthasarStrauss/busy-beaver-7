(* RRBA7_854.v — 5 machine-checked BB(7) RRBA proofs (shard 854) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_854_00 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LA0RD_0RE0LE_1RF---_0RB0LC_1RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_854_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LG_1LF0RG_1RB---_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_854_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LE0RE_1LC1LF_0LA---_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_854_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_0LB---_1RF1LD_0RB0RE_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_854_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD1RC_0RB1LE_1LF0LD_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
