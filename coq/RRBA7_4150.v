(* RRBA7_4150.v — 5 machine-checked BB(7) RRBA proofs (shard 4150) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4150_00 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LA0LF_1LF0RG_1LD1LE_1RF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4150_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0LD_0RF0RG_1RC0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4150_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_0LE0LA_1RD0RF_1RG0RF_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4150_03 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA0RF_0LF0LA_1RE0RG_1RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4150_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA0LB_1LF0RF_1RE1RG_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
