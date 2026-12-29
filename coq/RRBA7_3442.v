(* RRBA7_3442.v — 5 machine-checked BB(7) RRBA proofs (shard 3442) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3442_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RA0LD_1LB0LD_1RA0RF_1RC---_0LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3442_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RG_0RF---_0RD0RB_1LB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3442_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA0LG_1RA0RE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3442_03 : ~halts (TM_from_str "1RB---_1LB1RC_0LG1LD_1LE0LD_0RF0LG_0RB1LA_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3442_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD0LC_1RA1RG_0LF1LF_1RD0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
