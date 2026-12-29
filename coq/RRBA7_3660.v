(* RRBA7_3660.v — 5 machine-checked BB(7) RRBA proofs (shard 3660) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3660_00 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RF_0LB0RC_0RE1LG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3660_01 : ~halts (TM_from_str "1RB1LB_1LC0LE_---1LD_1LE0LA_1RF1RD_0RG1RB_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3660_02 : ~halts (TM_from_str "1RB1RB_1LC0LF_1LD1LB_1RE0LB_1RA0RE_0LG0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3660_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1LD_1LE1RA_1LC0LE_1RD0RG_1RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3660_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LC_0RE0RB_1LD0LB_0RG---_1RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
