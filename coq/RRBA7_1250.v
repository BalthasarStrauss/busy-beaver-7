(* RRBA7_1250.v — 5 machine-checked BB(7) RRBA proofs (shard 1250) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1250_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LC_1RA1LD_1RG1RF_0RE0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1250_01 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RA1RD_1LE---_1LF0LE_1LA1LA_1LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1250_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LD0LA_1RB0RB_0RC1RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1250_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_1LA1LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1250_04 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD1LF_0RE---_0RF1RE_1LB0RG_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
