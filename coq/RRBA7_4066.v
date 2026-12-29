(* RRBA7_4066.v — 5 machine-checked BB(7) RRBA proofs (shard 4066) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4066_00 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LE0RD_1RE1LC_0LF0RA_1LD1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4066_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RB_0LE---_0RA1LF_1RA0LG_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4066_02 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RE1LD_0LE---_1RF0LB_1LB0RF_1LE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4066_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RF_1LE1LE_1RA0LF_0LB0LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4066_04 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RC1LE_1LB0LB_1RG1LF_1LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
