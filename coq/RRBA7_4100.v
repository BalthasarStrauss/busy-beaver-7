(* RRBA7_4100.v — 5 machine-checked BB(7) RRBA proofs (shard 4100) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4100_00 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD---_0RE0RB_1LF1RG_0LB0LB_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4100_01 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD0LF_1LE0RD_0RC1LC_0RA1LF_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4100_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RF_1LE---_1RA0LF_1RG0LC_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4100_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RF_1LE---_1RA0LF_0LB0LC_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4100_04 : ~halts (TM_from_str "1RB0RB_1LC1LD_1RD1RA_0LE0RC_1LB1LF_1LB1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
