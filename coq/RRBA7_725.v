(* RRBA7_725.v — 5 machine-checked BB(7) RRBA proofs (shard 725) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_725_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE0LD_0RB1LA_1RF0LG_1LD0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_725_01 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LA0LE_0RG1LF_1LB1RD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_725_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_1LA0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_725_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0LD_1RE0RC_1LF---_1LA1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_725_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD0RA_0RB1RG_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
