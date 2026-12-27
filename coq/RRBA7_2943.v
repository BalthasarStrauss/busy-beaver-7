(* RRBA7_2943.v — 5 machine-checked BB(7) RRBA proofs (shard 2943) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2943_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1RE1LD_1RC0RA_1RG0RA_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2943_01 : ~halts (TM_from_str "1RB1LC_1LC1LD_1RE0LD_0LB1RG_0RD0RF_0RA---_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2943_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RB1LD_0LE---_1RF1LE_1RA0RC_0RF1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2943_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1RD_0RB0RB_1LA1LF_0LA0LG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2943_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RG_0LE0LF_1LA1LD_1LE0RB_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
