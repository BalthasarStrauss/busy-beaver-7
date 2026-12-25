(* RRBA7_663.v — 5 machine-checked BB(7) RRBA proofs (shard 663) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_663_00 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1LD_1LA0LC_1RF1LB_1RE0RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_663_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_663_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD---_0RE0LG_0RF1RE_1LC0RA_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_663_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1RG---_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_663_04 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1LC_1LE0LB_1RF0RF_1RB1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
