(* RRBA7_515.v — 5 machine-checked BB(7) RRBA proofs (shard 515) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_515_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LG1LF_0LD1RC_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_515_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_1LE0RD_1RA1RA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_515_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RF_0RF1LE_1LA1LC_0RB0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_515_03 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD1RG_1LE0LE_0RA1LD_---0RG_0LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_515_04 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1LG_1RE---_1RF0LA_1RG0RA_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
