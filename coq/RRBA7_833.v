(* RRBA7_833.v — 5 machine-checked BB(7) RRBA proofs (shard 833) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_833_00 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD1RC_1LE0RB_0LE1LF_0LA1LD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_833_01 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RF_1RA1LE_1LF0LD_0LA0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_833_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LF1LD_0LE1LB_0RF---_1RA0LG_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_833_03 : ~halts (TM_from_str "1RB0LF_0LC1LF_1LA1LD_0RE1LG_---0LC_1RG0RB_1LE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_833_04 : ~halts (TM_from_str "1RB1LC_0LC0RA_1RG1LD_0LE0LA_1RE1LF_1LB1RB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
