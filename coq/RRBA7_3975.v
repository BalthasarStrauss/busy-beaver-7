(* RRBA7_3975.v — 5 machine-checked BB(7) RRBA proofs (shard 3975) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3975_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1RB_1LF0LG_0LB0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3975_01 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LD_1RE1RF_1RA1RE_1LF0LG_1LC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3975_02 : ~halts (TM_from_str "1RB0RD_0RC0RE_0LD---_0LE1LE_1RA1RF_1LF0LG_1RG1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3975_03 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1LA_0LE0LB_0RG1RF_1LG---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3975_04 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LD1LD_1RB0LF_1RA---_1LG1RF_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
