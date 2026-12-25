(* RRBA7_885.v — 5 machine-checked BB(7) RRBA proofs (shard 885) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_885_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD1LC_1LC1RE_1LF0RD_1RA0LF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_885_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0RE0LC_1RF1RG_1RA0RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_885_02 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RE0RC_1LA0RF_1LG---_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_885_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RA_1LE1RB_1LF0LF_0RA0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_885_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0RF1LA_1LD1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
