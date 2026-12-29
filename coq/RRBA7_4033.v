(* RRBA7_4033.v — 5 machine-checked BB(7) RRBA proofs (shard 4033) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4033_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_0RE0RB_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4033_01 : ~halts (TM_from_str "1RB0RA_1LB0LC_1RD0RG_0LE0LD_1LF1LE_1RA0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4033_02 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1RD_0RB0LC_1LG1LF_0LD0LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4033_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LC_0LB1RE_0RF1LA_1RA1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4033_04 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RG_1RE1RA_0LF1LD_0LC1LG_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
