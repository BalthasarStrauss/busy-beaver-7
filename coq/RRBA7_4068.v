(* RRBA7_4068.v — 5 machine-checked BB(7) RRBA proofs (shard 4068) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4068_00 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0LG_1RE0RA_1LF1RC_0LG0LC_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4068_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE0LC_1RC0LC_1LG1RA_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4068_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RA_0LE0RG_0RF0LF_1RG0LB_0LC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4068_03 : ~halts (TM_from_str "1RB---_1LC0LE_0RG0LD_1RA1LB_1RF1LB_1RD0RC_1RF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4068_04 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LB_0LE1LG_0LF0LF_1RG0LG_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
