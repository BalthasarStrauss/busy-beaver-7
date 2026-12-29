(* RRBA7_3992.v — 5 machine-checked BB(7) RRBA proofs (shard 3992) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3992_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LE0LF_1RB1RA_1LB1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3992_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0RE0LB_0RB1LF_1RE1RA_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3992_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0LG_1LE---_1RC0LF_0LB1LC_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3992_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF0LD_0RE0LG_1LC---_1RB0LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3992_04 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RA_0LE0RD_1RB1LF_1RD0LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
