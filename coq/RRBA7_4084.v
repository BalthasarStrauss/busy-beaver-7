(* RRBA7_4084.v — 5 machine-checked BB(7) RRBA proofs (shard 4084) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4084_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0LD_0LE1LA_1LC0RB_0LC---_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4084_01 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1LA_---0LE_1LA1LF_0RF0LE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4084_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1LD---_0RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4084_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1RE1LF_0LB0LD_1LB0LE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4084_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_1LB0LD_---0RF_1RG1RG_1RC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
