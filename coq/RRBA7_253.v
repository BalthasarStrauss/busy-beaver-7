(* RRBA7_253.v — 5 machine-checked BB(7) RRBA proofs (shard 253) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_253_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_0LB0LG_0LG0RG_0LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_253_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB0LG_1RD0RE_0LC0LB_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_253_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1LG_1LA1LB_0LG0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_253_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_0LE0RF_1RC0LC_0RA1RD_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_253_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_1RC1LD_1LF0RC_1RG0LF_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
