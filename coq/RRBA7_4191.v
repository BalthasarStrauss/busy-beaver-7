(* RRBA7_4191.v — 5 machine-checked BB(7) RRBA proofs (shard 4191) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4191_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RF_1LE0LD_1LB0LG_1LF0RG_0LA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4191_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1LE_1RF0LC_1LC0LF_0LA0RG_1RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4191_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1RF_0LE0RA_1RD1LE_1RE0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4191_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA0RG_1LC1LG_1RB1LC_1LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4191_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD---_1LA0LF_1LF0RB_0LG0RD_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
