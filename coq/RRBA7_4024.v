(* RRBA7_4024.v — 5 machine-checked BB(7) RRBA proofs (shard 4024) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4024_00 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_0LE0RB_1LB0LB_1LG0LF_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4024_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LD_0RF0RE_1LF1RD_1LG0LA_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4024_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_1RE0LD_1LB1RF_0LD1RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4024_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0RB0LC_1RE1RA_0LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4024_04 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0RF0LE_0LG0RF_1RE0RB_1LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
