(* RRBA7_430.v — 5 machine-checked BB(7) RRBA proofs (shard 430) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_430_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0LE0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_430_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1LD_0RB0RG_1LD0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_430_02 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RE1LD_1LB1RF_1RE0RE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_430_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1RE_0LG1LF_1LF0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_430_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE0LD_1RA0LG_1RF0RD_1LE---_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
