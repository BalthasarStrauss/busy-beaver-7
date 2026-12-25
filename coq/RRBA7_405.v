(* RRBA7_405.v — 5 machine-checked BB(7) RRBA proofs (shard 405) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_405_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RG_0RE1RB_1LF1RD_0LB0LA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_405_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RE---_1RF1LB_1LG1RF_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_405_02 : ~halts (TM_from_str "1RB0RB_0RC---_1LC1RD_1RG0LE_0RA0LF_0LD1LG_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_405_03 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_405_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE0RB_0LF1LE_0RA0RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
