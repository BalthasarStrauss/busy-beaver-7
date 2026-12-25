(* RRBA7_312.v — 5 machine-checked BB(7) RRBA proofs (shard 312) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_312_00 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1LD_1RD1RA_1RF---_1RG0RD_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_312_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LA0LG_1LB0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_312_02 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RA1LD_1LE0LG_0RF0LC_---1LC_0LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_312_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RG_1LE0LF_0RB1RF_1LA1LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_312_04 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RF_0LE0LD_1RE0RC_1RG1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
