(* RRBA7_4013.v — 5 machine-checked BB(7) RRBA proofs (shard 4013) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4013_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1LA_1LE---_1LF1LE_1RF0LC_0RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4013_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE0RB_1RB0LE_0RD1RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4013_02 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RG1LD_0LE0LC_1RF0LC_1RA---_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4013_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LF0LD_1LE0RA_1LC1LF_1RC0LC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4013_04 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RF_1LE1LE_1RA0LF_0LB0LF_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
