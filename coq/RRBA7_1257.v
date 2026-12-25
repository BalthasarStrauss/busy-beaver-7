(* RRBA7_1257.v — 5 machine-checked BB(7) RRBA proofs (shard 1257) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1257_00 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1LE1RG_0LF0LE_1RF0RD_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1257_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RG_1LE0RA_0LF0RF_1RB1LD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1257_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB0RA_1LA---_0LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1257_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_1RF0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1257_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LG_0RB0LE_1LC0LE_1RD---_0LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
