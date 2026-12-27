(* RRBA7_2422.v — 5 machine-checked BB(7) RRBA proofs (shard 2422) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2422_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG1LD_1RD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2422_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2422_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_1RF0RB_0LC1LA_0RG0RD_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2422_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LF0LD_1LE0LE_1LB0LG_1LA---_0RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2422_04 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RG_1RF1LE_1LD0LE_1RA0RF_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
