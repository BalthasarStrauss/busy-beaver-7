(* RRBA7_750.v — 5 machine-checked BB(7) RRBA proofs (shard 750) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_750_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RC1RD_1RE1LD_1LA1RF_0RB0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_750_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0RC_0LE0LA_1LA---_1RG1RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_750_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LA_1RE1RA_0RF0LA_1RG---_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_750_03 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD0LC_1RE1LD_1RF1RA_1LB1RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_750_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_1LB0LC_1RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
