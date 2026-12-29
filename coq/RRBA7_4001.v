(* RRBA7_4001.v — 5 machine-checked BB(7) RRBA proofs (shard 4001) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4001_00 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RE_0RC1RB_1LF0RB_0LF0LG_1LA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4001_01 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RG_1RE1LF_1LF0RA_1RC0LG_0LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4001_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE1RA_0LB1RF_1LE0RG_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4001_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA0LF_0RD0RE_1RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4001_04 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1LF_1RE1LD_0RE0LF_1RA0LG_0LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
