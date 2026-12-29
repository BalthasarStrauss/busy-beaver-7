(* RRBA7_4202.v — 5 machine-checked BB(7) RRBA proofs (shard 4202) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4202_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LG_1RD0RA_1RG0RE_0LE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4202_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_1RF1RB_0LD1RB_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4202_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_1RF0LE_0RA0LD_1RA0LE_0LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4202_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4202_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1LE1RC_1LF0LG_1LA0RD_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
