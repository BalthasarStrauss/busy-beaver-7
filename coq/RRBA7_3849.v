(* RRBA7_3849.v — 5 machine-checked BB(7) RRBA proofs (shard 3849) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3849_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LB_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3849_01 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0LG_0RE0RF_1LB1RA_1LC1RD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3849_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LC_1LE1RA_0RB1LF_0LD1LF_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3849_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_0RE0LG_0LB1RE_1RA1LB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3849_04 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LD0RB_0LE0LB_1RA1RC_0RA0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
