(* RRBA7_4173.v — 5 machine-checked BB(7) RRBA proofs (shard 4173) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4173_00 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LB0RA_0LF0LD_1LA1LG_1LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4173_01 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0LE1RD_1LF0RF_1RG0LB_0RD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4173_02 : ~halts (TM_from_str "1RB---_1LC0LE_0RG0LD_1RA1LB_1LB0RF_1RD0RC_1RF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4173_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LA_1RA1LG_1RB0RG_1RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4173_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0LC1LG_1RF1LA_1RB1RB_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
