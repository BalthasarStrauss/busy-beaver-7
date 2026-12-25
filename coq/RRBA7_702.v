(* RRBA7_702.v — 5 machine-checked BB(7) RRBA proofs (shard 702) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_702_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1RF_1RA---_0RG0RB_0LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_702_01 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RD1LD_0LE0LC_1RA1LF_1LE1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_702_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_0RE---_1LE1LF_1LA0LF_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_702_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LD_1RE0LG_1LF0LF_0RB1LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_702_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB1RF_1RA0RB_1RG0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
