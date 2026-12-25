(* RRBA7_264.v — 5 machine-checked BB(7) RRBA proofs (shard 264) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_264_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RF_1LA0RA_0LF1LG_1LD1RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_264_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RE0LD_0RB1LC_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_264_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LF_1LA0RF_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_264_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LC_0RE0LG_1RB1RF_0LC1RA_0RF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_264_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1LA1LE_0LB0RF_1LA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
