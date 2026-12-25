(* RRBA7_622.v — 5 machine-checked BB(7) RRBA proofs (shard 622) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_622_00 : ~halts (TM_from_str "1RB1RC_0LC1LE_1RA1LD_0RE0LD_0LF0RC_1LG---_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_622_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA1LD_1LC1LE_1RF0LC_1LD0RF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_622_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0LC_1RE1RE_1LA0LB_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_622_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD---_0LA0LD_0RF0RB_1RG0RA_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_622_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1LA_0RF0RB_0LC0LF_0RG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
