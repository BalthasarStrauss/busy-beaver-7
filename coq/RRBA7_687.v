(* RRBA7_687.v — 5 machine-checked BB(7) RRBA proofs (shard 687) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_687_00 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RD1LD_1RE1RA_1RG1RA_1RE---_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_687_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE1RC_0RD0LG_0LF1RB_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_687_02 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LC1LD_1LA1LB_0RF0RD_0LA0RG_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_687_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_687_04 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0RA_0LE0LG_1RE1LF_0LD0LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
