(* RRBA7_2337.v — 5 machine-checked BB(7) RRBA proofs (shard 2337) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2337_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0LB0LA_0RG1RF_0RB---_1RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2337_01 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RB_0LE1LD_0LF0LG_0RA1LE_0RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2337_02 : ~halts (TM_from_str "1RB0LE_1RC0LA_0LD0RG_0LB1RE_0RF0LD_1LD1RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2337_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1LD_0RA1LD_1RG0LB_0LC---_1RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2337_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LA0RB_0RF---_1RA1RG_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
