(* RRBA7_4203.v — 5 machine-checked BB(7) RRBA proofs (shard 4203) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4203_00 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1LE1RC_1LF0LG_1LA0RD_0LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4203_01 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LB_1RA0LB_0RF0LC_0RG0RB_0LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4203_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LE0RG_0LF0LE_1RF0LG_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4203_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RE0LD_1LB0RA_0RE0LC_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4203_04 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LC0LE_1LF1LC_0LG0LD_1LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
