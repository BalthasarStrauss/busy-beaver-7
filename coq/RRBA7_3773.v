(* RRBA7_3773.v — 5 machine-checked BB(7) RRBA proofs (shard 3773) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3773_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RF_1RA1LD_0RA1LE_1RG0LA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3773_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE1LD_0RE1LC_1RA0LB_0LA1RA_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3773_02 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1LA_1LE---_1LF1LE_1RF0LC_0RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3773_03 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LA_1RE1RF_1RF1RA_1LE0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3773_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1LA_1LC0RA_0RF0LE_0LB0RG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
