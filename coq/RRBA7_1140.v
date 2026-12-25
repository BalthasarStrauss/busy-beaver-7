(* RRBA7_1140.v — 5 machine-checked BB(7) RRBA proofs (shard 1140) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1140_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RA_0RC0LE_---1LF_1LB1RD_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1140_01 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RE1LD_1LB0LA_0RF0RE_1LF0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1140_02 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1140_03 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RD_1RE0LA_1LF1RD_0LG0LF_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1140_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RB_1LE1LF_0RD1LC_0LA---_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
