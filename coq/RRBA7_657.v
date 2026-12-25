(* RRBA7_657.v — 5 machine-checked BB(7) RRBA proofs (shard 657) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_657_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB0LD_1LE0LD_1LB0LF_0LA0LA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_657_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RF_0LA---_1LD0LC_1LD0RG_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_657_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LC1LC_0RB1RB_1LG1LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_657_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RF0RB_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_657_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0LD_0LE0RA_1LG1LF_0LC---_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
