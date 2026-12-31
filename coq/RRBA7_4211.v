(* RRBA7_4211.v — 5 machine-checked BB(7) RRBA proofs (shard 4211) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4211_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_1LE---_0LB0LG_0LA0RB_0LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4211_01 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RA0LE_1LC1LC_0RD0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4211_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RE_1RB0LC_0LD0LF_1RG---_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4211_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0RE_1LC0LE_1LF0LC_1RA1LD_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4211_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE0RF_0LF0LD_0RG0LA_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
