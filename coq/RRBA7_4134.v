(* RRBA7_4134.v — 5 machine-checked BB(7) RRBA proofs (shard 4134) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4134_00 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RA_0LE1LD_0LF0RF_1LG0LE_0LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4134_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0RF_1LE1LE_1RF0LE_0LC0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4134_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_---0LC_1RE0LF_0RA1RA_0LC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4134_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_0RE0RG_0RF---_1LF0LA_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4134_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF0LA_1LA---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
