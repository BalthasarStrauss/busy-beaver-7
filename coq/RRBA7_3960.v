(* RRBA7_3960.v — 5 machine-checked BB(7) RRBA proofs (shard 3960) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3960_00 : ~halts (TM_from_str "1RB0RG_1LC0RG_0RD1LB_1LF1LE_0LD---_1RG0RD_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3960_01 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LB0LD_1LE1LG_1LF0RB_1RE---_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3960_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1LE_1LC1RE_1RA1RF_---0LC_1RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3960_03 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RF1LD_1LE0LC_1LB---_0LC0RB_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3960_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RC_1LE1LG_1LB---_1RA0RF_0LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
