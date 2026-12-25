(* RRBA7_767.v — 5 machine-checked BB(7) RRBA proofs (shard 767) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_767_00 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0RE1RA_0LB1RF_0RG---_0RE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_767_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1RC_0LE0LD_1RF0RC_1RF0RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_767_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB0RF_1RA0RB_1RG1LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_767_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LD_1RE0LG_1LC0RF_1RD0RA_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_767_04 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RA_1LE0LD_1LB1LF_---1RG_0LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
