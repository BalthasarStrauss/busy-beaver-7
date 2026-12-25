(* RRBA7_347.v — 5 machine-checked BB(7) RRBA proofs (shard 347) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_347_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_1LG1LA_1RC1LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_347_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RF_0RG1LA_---0LD_1RA0RC_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_347_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LF0LE_1LF0LE_1RG1LD_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_347_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RA_1LE1RD_0RG1LF_0LA1LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_347_04 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1RG_1RB0LE_1RF0LE_0RC---_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
