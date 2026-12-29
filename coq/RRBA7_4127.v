(* RRBA7_4127.v — 5 machine-checked BB(7) RRBA proofs (shard 4127) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4127_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_0LC1LA_1RF1LE_1RB0RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4127_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA1LD_1RE1LA_0RD0LF_0LC1LE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4127_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0RD0LE_1LA1LD_0LE---_0RE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4127_03 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RE1RD_1LB1RF_1RA1RG_0RC---_0LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4127_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LE0LB_1RA0LD_1RG0LE_0RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
