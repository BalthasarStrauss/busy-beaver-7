(* RRBA7_4132.v — 5 machine-checked BB(7) RRBA proofs (shard 4132) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4132_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_0RD1RF_0LE---_1LB1LE_0RA1LG_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4132_01 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RD1LB_1LE1RA_1RD0LA_1RG---_1RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4132_02 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LE0RD_1LB1LE_1RA0LB_1RG0RE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4132_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_0LC1LF_1RA1LG_1RB1RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4132_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE0RB_1RC1LG_0LF1LC_1LA0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
