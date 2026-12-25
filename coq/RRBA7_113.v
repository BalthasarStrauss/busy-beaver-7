(* RRBA7_113.v — 5 machine-checked BB(7) RRBA proofs (shard 113) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_113_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LB_1RA0LE_1LC1RC_---1RG_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_113_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LE_1RA1LE_0LC1RF_---1LG_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_113_02 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RG0RD_1LE---_0LF0LD_1LG0RG_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_113_03 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LD1RD_0LE0LB_1LF1LC_1RB1RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_113_04 : ~halts (TM_from_str "1RB0RB_0LC1RD_0LF1LA_1LE1RC_1LC1LD_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
