(* RRBA7_3966.v — 5 machine-checked BB(7) RRBA proofs (shard 3966) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3966_00 : ~halts (TM_from_str "1RB1RF_1RC0RE_0RD0RA_0LE---_0LA1LA_1LF0LG_1LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3966_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RB_0LE1RF_1LA0RD_1LA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3966_02 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LB1LF_1RF0RG_1LC1LE_1LB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3966_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE1LD_0RF0LG_1LF0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3966_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1LE1RC_1LF0LG_1LA0RD_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
