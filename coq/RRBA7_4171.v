(* RRBA7_4171.v — 5 machine-checked BB(7) RRBA proofs (shard 4171) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4171_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1LE0LB_1RF0LD_0RF0RA_0RD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4171_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_0RE1LE_0RA0LF_1LA1RD_1RE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4171_02 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RF_1LE0LD_1RB1LA_1RE0RA_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4171_03 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LB0RD_1RE1LC_1RA0RF_0RC0LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4171_04 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RB_1LE0RG_1LF0LD_1RB0LA_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
