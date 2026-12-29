(* RRBA7_3759.v — 5 machine-checked BB(7) RRBA proofs (shard 3759) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3759_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1LB_1LE0RG_0RA0LC_1RD0RA_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3759_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_1RF1LB_1RA1LG_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3759_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RB1RB_1LA0LB_1RF0RG_1LG1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3759_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1LA_1LF1RE_1RB0RD_0LE0RB_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3759_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RC_0RD0LE_1LF1LD_1RB1LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
