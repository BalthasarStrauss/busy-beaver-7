(* RRBA7_4097.v — 5 machine-checked BB(7) RRBA proofs (shard 4097) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4097_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_1LA---_1LA0LG_0RB1RD_1LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4097_01 : ~halts (TM_from_str "1RB0LE_1LB1RC_---1RD_0RE0RA_1LF0RG_0LA1LA_0RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4097_02 : ~halts (TM_from_str "1RB0LE_1LC---_0LA0LD_0RE1RB_1LF0RG_1LG0LC_1RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4097_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0RF_0LF1RE_1LD1LA_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4097_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD1RF_1LB1LE_1RC1LA_0RB1RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
