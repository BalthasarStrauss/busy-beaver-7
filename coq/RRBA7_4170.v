(* RRBA7_4170.v — 5 machine-checked BB(7) RRBA proofs (shard 4170) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4170_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_1LE0RA_0LB1LC_1RD0RG_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4170_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LC_0LE0LE_1RA0LG_---0RG_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4170_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA0LD_0LE0RF_1LB0LC_---1RG_1LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4170_03 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0RG_1LE1LE_1RA0LC_0RA---_0LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4170_04 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LC_1RE1LC_---0RA_1RG0RF_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
