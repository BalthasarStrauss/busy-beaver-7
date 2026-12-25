(* RRBA7_1392.v — 5 machine-checked BB(7) RRBA proofs (shard 1392) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1392_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0RB_0LE0LD_1LA0LG_0RC1LG_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1392_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LD_1LE0RC_1LF0LG_0LC0RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1392_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_1LE0LD_0RB1LA_0LA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1392_03 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RC_1LE1RA_1LB1LF_0RG0LB_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1392_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1RD_0RC1RF_0LC1RB_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
