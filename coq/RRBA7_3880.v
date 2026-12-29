(* RRBA7_3880.v — 5 machine-checked BB(7) RRBA proofs (shard 3880) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3880_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1LA_1RE1RF_0LF0RA_1LD1LG_0LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3880_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_0LD1RB_1RE0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3880_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RD0LE_0LC1RB_1RA0RC_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3880_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LC_1LA0LB_1RE0RF_1LF1RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3880_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0LD_1LE0LD_1RF1LC_1RG0RA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
