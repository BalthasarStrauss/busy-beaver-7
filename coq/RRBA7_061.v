(* RRBA7_061.v — 5 machine-checked BB(7) RRBA proofs (shard 61) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_061_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG1LE_0RF0LB_1LC1RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_061_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1LG_1RE0LF_1LD1RB_0RF1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_061_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE0RD_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_061_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA0LE_1LF0RF_1LG---_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_061_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LF1LE_1LD1LA_1RB1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
