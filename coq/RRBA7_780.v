(* RRBA7_780.v — 5 machine-checked BB(7) RRBA proofs (shard 780) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_780_00 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LE_1LC0RA_1LC0LE_0RG---_0RE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_780_01 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LC_1LE0RA_1LF0LF_1RA0RG_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_780_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RB_0LE1LC_0RA1LF_1LD1LB_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_780_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_1LA0LE_0RB0LD_0RC1RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_780_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RD1RD_1LE0RC_0LE0LF_1RG1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
