(* RRBA7_4031.v — 5 machine-checked BB(7) RRBA proofs (shard 4031) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4031_00 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RF1LD_1LE0LC_1LA0RB_1RG---_1LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4031_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RE0RD_1LB1RC_1LF0RG_1RA1LA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4031_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RE0RD_1LB1RC_1LF0RG_1RA1LA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4031_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RB_1RE1RG_1LA0RD_1LB0LA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4031_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LA_0RD0LE_1LA1LD_0RE0LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
